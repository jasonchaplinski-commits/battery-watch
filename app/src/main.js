// Battery Watch — native Android app. Created by Jason Chaplinski.
// Read-only: the app only ever sends the starters' own "send readings" and "send history" requests.
import { BleClient } from '@capacitor-community/bluetooth-le';
import { KeepAwake } from '@capacitor-community/keep-awake';
import { Device } from '@capacitor/device';
import { LocalNotifications } from '@capacitor/local-notifications';
import { ForegroundService } from '@capawesome-team/capacitor-android-foreground-service';
import { ScreenOrientation } from '@capacitor/screen-orientation';
import { Browser } from '@capacitor/browser';
import { App } from '@capacitor/app';
import { SystemBars, SystemBarsStyle } from '@capacitor/core';
import { SVC, WR, NT, REQ_REALTIME, REQ_HISTORY, REQ_FORCE_PREP, REQ_FORCE_GO, reqTime, reqCranks, parseCranks, decodePacket, parseRealtime, parseHistory } from './protocol.js';
import { socFromVolt, CHARGING_V, BOOST_V, SURFACE_V, RUN_V, MIN2, HOUR, DAY, fmtF,
         histSeries, findStarts, morningRest, overnightDrain, grade } from './battery.js';

const APP_VERSION = __APP_VERSION__;
const REPO = 'jasonchaplinski-commits/battery-watch';

/* ---------- storage ---------- */
const store = {
  get(k, d) { try { const v = localStorage.getItem(k); return v == null ? d : JSON.parse(v); } catch { return d; } },
  set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); return true; } catch { return false; } },
  del(k) { try { localStorage.removeItem(k); } catch {} },
};
// Known starters (serial number = Bluetooth address) get friendly names automatically
const KNOWN = {
  'DC:04:5A:24:F7:84': ['24 Frontier', 'BS300'],
  'C8:17:F5:B7:6D:F8': ['15 RAV4', 'BS200'],
  'C8:17:F5:22:1B:C4': ['Box', 'BS200'],
};
let devices = store.get('bw_devices', []);       // [{id: MAC, name, model, type, installed}]
let current = store.get('bw_current', devices[0] ? devices[0].id : null);
let tab = 'battery', metric = 'soc', range = 5, editing = null;
const meta = id => Object.assign({ lastCharging: 0, last: null, maxTemp: null, lastTrip: null }, store.get('bw_meta_' + id, {}));
const saveMeta = (id, m) => store.set('bw_meta_' + id, m);
const loadHist = id => store.get('bw_hist_' + id, null);
const saveHist = (id, h) => store.set('bw_hist_' + id, h);
const dev = id => devices.find(d => d.id === id);
// alert settings (declared early: the Settings controls are wired up at load time)
const AL_DEF = { low: true, full: true, chgdone: true, weak: true, draw: true, starter: true, grade: true };
const alOn = k => store.get('bw_al_' + k, AL_DEF[k]);
const alLo = () => +store.get('bw_al_lo', 50), alHi = () => +store.get('bw_al_hi', 90);
const serial = id => id.replace(/:/g, '');

/* ---------- helpers ---------- */
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const ago = t => { const m = Math.round((Date.now() - t) / 60000); if (m < 1) return 'just now'; if (m < 60) return m + ' min ago'; const h = Math.round(m / 60); return h < 48 ? h + ' h ago' : Math.round(h / 24) + ' days ago'; };
const fmtDT = t => new Date(t).toLocaleString([], { month: 'short', day: 'numeric', hour: 'numeric', minute: '2-digit' });
const fmtD = t => new Date(t).toLocaleDateString([], { month: 'short', day: 'numeric' });
const toDV = u8 => new DataView(u8.buffer.slice(u8.byteOffset, u8.byteOffset + u8.byteLength));
function pill(el, text, cls) { el.textContent = text; el.className = 'pill ' + cls; }
let toastT; function toast(msg, ms = 3500) { const t = $('toast'); t.textContent = msg; t.classList.remove('hide'); clearTimeout(toastT); toastT = setTimeout(() => t.classList.add('hide'), ms); }

// Nissan's smart alternator can rest for minutes while driving (battery drops to ~11.9 V),
// so the engine counts as running until there has been no charging voltage for 5 minutes.
const RUN_LATCH = 5 * 60000;
// (a charger ending also stamps lastCharging for the settling clock; that must not read as the engine running)
const isRunning = m => !!(m && m.lastCharging && m.lastCharging !== m.chgEnd && m.last && m.last.t - m.lastCharging < RUN_LATCH && Date.now() - m.last.t < 60000);
// A single blip over 13 V (the starter switching modes, a module waking up) isn't the engine:
// charging voltage has to hold for 30 s before we call it running. Once running, any charging reading counts.
// Nissan's smart charging flips between boost and resting every 10–30 s, so "sustained" means at least
// 4 charging readings (~20 s of charging at 5 s polling) within the last 2 minutes — not 30 s in a row.
const chgSince = {};
const chargingCount = (id, now) => (liveBuf[id] || []).filter(p => now - p.t <= 120000 && p.v >= RUN_V).length;
// Parked and the voltage has fallen noticeably in the last 15 min = something is drawing power right now.
const DRAW_DROP = 0.15;
function powerDraw(id, r, m) {
  if (m.lastCharging && r.t - m.lastCharging < 30 * 60000) return null;   // just parked: that's surface charge fading, not a load
  if (chargingCount(id, r.t) >= 1 || m.chg) return null;                              // charging voltage in the last 2 min: engine/charger, not a load
  const pts = (liveBuf[id] || []).filter(p => r.t - p.t <= 15 * 60000 && p.v < RUN_V);
  if (pts.length < 3) return null;
  const top = pts.reduce((a, p) => p.v > a.v ? p : a);
  return top.v - r.volt >= DRAW_DROP && top.t < r.t ? { before: top.v, drop: top.v - r.volt, since: top.t } : null;
}

/* ---------- starter state ---------- */
// The starter only counts as charging when its readings are actually climbing over the last few minutes.
// A full pack resting at 13.8 V is just sitting there (Ancel calls this "Idle"), whatever its percentage.
// The pack refills in a couple of minutes, so look at the last minute: climbing % or voltage = charging.
function starterCharge(id, r) {
  if (r.starterMode != null) return r.starterMode === 2 ? { eta: r.fullIn ? r.fullIn * 1000 : null } : null;   // the starter says so itself
  const pts = (liveBuf[id] || []).filter(p => p.sv != null && r.t - p.t <= 60000 && p.t < r.t);
  const first = pts[0];
  if (!first || r.t - first.t < 15000 || r.starterPct >= 100) return null;
  if (!(r.starterPct - first.sp >= 2 || r.starterVolt - first.sv >= 0.1)) return null;
  const rate = (r.starterPct - first.sp) / (r.t - first.t);            // % per ms
  return { eta: rate > 0 ? (100 - r.starterPct) / rate : null };
}
const fmtEta = ms => { const s = Math.round(ms / 1000); return s < 60 ? s + ' s' : Math.floor(s / 60) + ':' + String(s % 60).padStart(2, '0'); };
function starterState(id, r) {
  const ch = starterCharge(id, r);
  if (ch) return '⚡ Charging' + (ch.eta && ch.eta < 20 * 60000 ? ' · full ' + fmtEta(ch.eta) : '');
  if (r.starterPct >= 90) return '● Ready';
  if (r.starterPct >= 50) return '● Idle';
  return '● Low';
}

/* ---------- expandable note under the batteries ---------- */
let noteOpen = false, noteKey = '';
function setNote(short, detail) {
  const key = short + '|' + (detail ? 1 : 0);
  if (key !== noteKey) { noteKey = key; noteOpen = false; }
  const el = $('carNote');
  el.classList.toggle('tap', !!detail);
  el.innerHTML = esc(short) + (detail ? (noteOpen ? `<div class="noteMore">${esc(detail)}</div><span class="noteTog">Show less ▴</span>` : ' <span class="noteTog">ⓘ More</span>') : '');
}
$('carNote').onclick = () => { if ($('carNote').classList.contains('tap')) { noteOpen = !noteOpen; render(); } };

/* ---------- battery state ---------- */
// Charge bands. Smart-charging vehicles (like the Frontier) deliberately sit around 70–80%,
// so 60–79% is normal, not "low".
const band = soc => soc >= 80 ? { label: '✓ Healthy', short: 'Healthy', col: 'var(--good)', hex: '#3ddc84', pill: 'p-good' }
  : soc >= 60 ? { label: '✓ Normal', short: 'Normal', col: 'var(--good)', hex: '#3ddc84', pill: 'p-good' }
  : soc >= 40 ? { label: '! Low', short: 'Low', col: 'var(--warn)', hex: '#ffb020', pill: 'p-warn' }
  : { label: '! Very low — charge it', short: 'Very low', col: 'var(--bad)', hex: '#ff5a5f', pill: 'p-bad' };
// Super starter pack: green 60+, yellow 30–59, red under 30
const starterCol = pct => pct >= 60 ? 'var(--good)' : pct >= 30 ? 'var(--warn)' : 'var(--bad)';
function batteryState(d, m) {
  const r = m.last; if (!r) return null;
  if (m.chg) return { charging: true, charger: true };
  if (r.volt >= RUN_V || isRunning(m)) return { charging: true };
  if (m.gap && !m.gap.done && Date.now() - m.gap.to < 30 * 60000)
    return { soc: socFromVolt(r.volt, d.type), conf: 'Medium', checking: true, note: "Back in touch. Checking the starter's log for while the app was away, in case the truck ran." };
  const soc = socFromVolt(r.volt, d.type), since = Date.now() - (m.lastCharging || 0);
  let conf, note;
  // after a plug-in charger the surface charge is bigger and fades slower than after a drive:
  // wait 4 h and for the voltage to stop sliding before calling it the real level
  const lh = m.chgHist && m.chgHist[m.chgHist.length - 1], afterChg = lh && m.lastCharging && Math.abs(lh.end - m.lastCharging) < 5 * 60000;
  // still sliding? look at the last 2 h; up to 24 h after a charge, if the app hasn't watched long enough to tell, assume yes
  const w2 = (liveBuf[d.id] || []).filter(p => Date.now() - p.t <= 2 * HOUR), watched = w2.length >= 10 && w2[0].t <= Date.now() - 90 * 60000;
  const sliding = watched ? w2[0].v - r.volt >= 0.02 : since < 24 * HOUR;
  if (afterChg && r.volt <= SURFACE_V && (since < SETTLE_CHG || (since < 24 * HOUR && sliding))) {
    conf = since < 30 * 60000 ? 'Low' : 'Medium'; note = 'Settling after the charger. The real level shows 12–24 hours after unplugging, once the voltage stops sliding.';
    return { soc, conf, note };
  }
  if (!m.lastCharging) { conf = 'Medium'; note = 'Not sure how long it has rested — accurate after 2+ hours parked.'; }
  else if (r.volt > SURFACE_V || since < 30 * 60000) { conf = 'Low'; note = 'Recently driven or charged, so it reads high. Check again after 2+ hours parked.'; }
  else if (since < 2 * HOUR) { conf = 'Medium'; note = 'Parked under 2 hours — most accurate after 2–4 hours of rest.'; }
  else { conf = 'High'; note = 'Rested battery — this is the real charge level.'; }
  return { soc, conf, note };
}
// SoC series for charts: resting voltage → %, held steady while the engine runs
function socSeries(s, type) {
  // only trust readings with the engine off for 2 h before and 10 min after (no surface charge), median of 5 to drop brief load dips
  const run = s.map(p => p.v >= RUN_V), n = s.length, out = []; let last = null;
  const prefix = new Int32Array(n + 1); for (let i = 0; i < n; i++) prefix[i + 1] = prefix[i] + (run[i] ? 1 : 0);
  const anyRun = (a, b) => prefix[Math.min(n, Math.max(0, b))] - prefix[Math.max(0, a)] > 0;
  for (let i = 0; i < n; i++) {
    if (!anyRun(i - 60, i + 6)) {
      const win = s.slice(Math.max(0, i - 2), i + 3).map(p => p.v).sort((a, b) => a - b);
      if (win[win.length - 1] - win[0] <= 0.15) last = socFromVolt(win[win.length >> 1], type);   // skip unsteady stretches (cranking, loads)
    }
    if (last != null) out.push({ t: s[i].t, v: last });
  }
  return out;
}
/* ---------- charts ---------- */
function setupCanvas(c, hOverride) {
  const dpr = Math.min(window.devicePixelRatio || 1, 3), w = c.clientWidth || 320;
  const h = hOverride || +c.dataset.h || 160;
  c.width = w * dpr; c.height = h * dpr; c.style.height = h + 'px';
  const x = c.getContext('2d'); x.setTransform(dpr, 0, 0, dpr, 0, 0); x.clearRect(0, 0, w, h); x.font = '11px system-ui';
  return { x, w, h };
}
function lineChart(c, pts, o = {}, hOverride) {
  const { x, w, h } = setupCanvas(c, hOverride), L = 38, R = 8, T = 8, B = 20;
  if (pts.length < 2) { x.fillStyle = '#8a9aa6'; x.fillText('No data yet — connect to the starter', L, h / 2); return; }
  const t0 = pts[0].t, t1 = pts[pts.length - 1].t;
  let { yMin, yMax } = o;
  const X = t => L + (t - t0) / ((t1 - t0) || 1) * (w - L - R), Y = v => T + (yMax - v) / (yMax - yMin) * (h - T - B);
  x.strokeStyle = '#25313b'; x.fillStyle = '#8a9aa6'; x.lineWidth = 1;
  (o.ticks || []).forEach(v => { x.beginPath(); x.moveTo(L, Y(v)); x.lineTo(w - R, Y(v)); x.stroke(); x.fillText(o.tickFmt ? o.tickFmt(v) : v, 2, Y(v) + 4); });
  (o.guides || []).forEach(g => { x.setLineDash([4, 4]); x.strokeStyle = g.c; x.beginPath(); x.moveTo(L, Y(g.v)); x.lineTo(w - R, Y(g.v)); x.stroke(); x.setLineDash([]); });
  if (o.fill) {
    x.fillStyle = o.fill; x.beginPath(); x.moveTo(X(t0), Y(yMin));
    pts.forEach(p => x.lineTo(X(p.t), Y(Math.max(yMin, Math.min(yMax, p.v))))); x.lineTo(X(t1), Y(yMin)); x.fill();
  }
  x.strokeStyle = o.color || '#ffd23f'; x.lineWidth = o.lw || 1.6; x.beginPath();
  pts.forEach((p, i) => { const px = X(p.t), py = Y(Math.max(yMin, Math.min(yMax, p.v))); i ? x.lineTo(px, py) : x.moveTo(px, py); }); x.stroke();
  (o.overlays || []).forEach(ov => {
    const ps = ov.pts.filter(p => p.t >= t0 && p.t <= t1); if (ps.length < 2) return;
    x.strokeStyle = ov.color; x.lineWidth = ov.lw || 2; x.setLineDash(ov.dash || []); x.beginPath();
    ps.forEach((p, i) => { const px = X(p.t), py = Y(Math.max(yMin, Math.min(yMax, p.v))); i ? x.lineTo(px, py) : x.moveTo(px, py); }); x.stroke(); x.setLineDash([]);
  });
  (o.marks || []).forEach(m => { x.fillStyle = m.c || '#ff5a5f'; x.beginPath(); x.arc(X(m.t), Y(Math.max(yMin, m.v)), 3.5, 0, 7); x.fill(); });
  x.fillStyle = '#8a9aa6'; const f = o.xfmt || fmtD;
  const n = Math.max(2, Math.min(6, Math.floor((w - L) / 90)));
  for (let i = 0; i < n; i++) { const t = t0 + (t1 - t0) * i / (n - 1), s = f(t), px = X(t) - (i === n - 1 ? x.measureText(s).width : i ? x.measureText(s).width / 2 : 0); x.fillText(s, px, h - 5); }
}
function drawMain(canvas, d, hOverride) {
  const h = loadHist(d.id), s = histSeries(h);
  // live readings since the last history sync, one point per 2 minutes like the starter's own log, so the chart runs to now
  const lastT = s.length ? s[s.length - 1].t : 0, live = [];
  (liveBuf[d.id] || []).forEach(p => { if (p.t > lastT + 60000 && (!live.length || p.t - live[live.length - 1].t >= 2 * 60000)) live.push({ t: p.t, v: p.v }); });
  const all = s.concat(live), cutoff = (all.length ? all[all.length - 1].t : Date.now()) - range * DAY, pts = all.filter(p => p.t >= cutoff);
  const xf = range <= 1 ? (t => new Date(t).toLocaleTimeString([], { hour: 'numeric' })) : fmtD;
  if (metric === 'soc') {
    // while a plug-in charger is on (and while the battery settles after), voltage isn't a level: hold the line and
    // draw the charge estimate dashed on top instead
    const m = meta(d.id), sess = [...(m.chgHist || []), ...(m.chg ? [{ start: m.chg.start, end: Date.now(), pts: m.chg.pts || [] }] : [])];
    let soc = socSeries(pts, d.type);
    if (m.chg && soc.length && Date.now() - soc[soc.length - 1].t > 60000) soc.push({ t: Date.now(), v: soc[soc.length - 1].v });
    // the charge estimate at time t: from the session's own log, or a straight climb from start to end level
    const estAt = (x, t) => {
      const ps = (x.pts || []).filter(q => q.e != null);
      const endV = x.soc != null ? x.soc : (m.chg ? m.chg.est : x.startSoc);
      if (ps.length) { if (t <= ps[0].t) return ps[0].e; for (let i = 1; i < ps.length; i++) if (t <= ps[i].t) { const a = ps[i - 1], b = ps[i]; return a.e + (b.e - a.e) * (t - a.t) / ((b.t - a.t) || 1); } return x.end && t > ps[ps.length - 1].t ? endV : ps[ps.length - 1].e; }
      return x.startSoc + (endV - x.startSoc) * Math.min(1, (t - x.start) / (((x.end || Date.now()) - x.start) || 1));
    };
    // during a charge the line follows the estimate; after unplugging it holds there until the rested reading takes over
    soc = soc.map(p => {
      for (const x of sess) {
        const settleEnd = x.restedT || (x.end + SETTLE_CHG);
        if (p.t >= x.start && p.t <= x.end) return { t: p.t, v: estAt(x, p.t) };
        if (p.t > x.end && p.t < settleEnd) return { t: p.t, v: x.soc != null ? x.soc : estAt(x, x.end) };
      }
      return p;
    });
    const overlays = sess.map(x => { const ps = (x.pts || []).length ? x.pts.map(q => ({ t: q.t, v: q.e })) : [{ t: x.start, v: x.startSoc }, { t: x.end, v: x.soc != null ? x.soc : estAt(x, x.end) }]; return { pts: ps, color: '#3ddc84', dash: [5, 4] }; });
    lineChart(canvas, soc, { yMin: 0, yMax: 100, ticks: [0, 25, 50, 75, 100], tickFmt: v => v + '%', color: '#3ddc84', fill: 'rgba(61,220,132,.15)', xfmt: xf, overlays }, hOverride);
  } else {
    lineChart(canvas, pts, { yMin: 11, yMax: 15, ticks: [11, 12, 13, 14, 15], tickFmt: v => v + 'V', color: '#ffd23f', fill: 'rgba(255,210,63,.12)', lw: 1.2,
      guides: [{ v: CHARGING_V, c: '#2ad4c6' }], marks: findStarts(pts).map(x => ({ t: x.t, v: x.v })), xfmt: xf }, hOverride);
  }
  return h;
}

/* ---------- rendering ---------- */
const fmtT = c => c == null ? '—' : store.get('bw_unit', 'F') === 'C' ? (Math.round(c * 10) / 10) + '°C' : fmtF(c);
function render() {
  const d = dev(current);
  document.querySelectorAll('.tabs button').forEach(b => b.classList.toggle('on', b.dataset.t === tab));
  ['battery', 'starter', 'history', 'devices', 'settings'].forEach(t => $('v-' + t).classList.toggle('hide', t !== tab));
  const live = d && conns.has(d.id);
  $('btDot').classList.toggle('on', !!live);
  $('model').textContent = d ? d.model || 'Ancel' : '—';
  $('vehName').textContent = d ? d.name : 'Battery Watch';
  const m = d ? meta(d.id) : null;
  $('vehSub').textContent = !d ? 'Add a vehicle in Devices' : (status[d.id] || (live ? 'Connected · live' : m.last ? 'Last reading ' + ago(m.last.t) : 'Not connected')) ;
  if (tab === 'battery') { try { renderVisit(d, m); } catch (e) { console.error(e); $('visitCard').classList.add('hide'); } renderBattery(d, m, live); renderDrive(d, m, live); renderHomeCrank(d, m); if (d) renderChargeCard(d, m); else $('chgSec').classList.add('hide'); }
  try { renderReport(d, m); } catch (e) { console.error(e); }
  if (tab !== 'history') $('reportSec').classList.add('hide');
  if (tab === 'starter') renderStarter(d, m, live);
  if (tab === 'history') { renderChartCard(d, m); renderHistory(d, m); }
  if (tab === 'devices') renderGarage();
  if (tab === 'settings') renderSettings();
}

/* ---------- "Since you last checked": what happened while the app was closed, in one sentence ---------- */
let appVisible = true;
const visitFrom = {};                                   // per vehicle: when the app last showed it (before this visit)
devices.forEach(d => { visitFrom[d.id] = store.get('bw_seen_' + d.id, null); });
function markSeen() { if (appVisible && current) store.set('bw_seen_' + current, Date.now()); }
setInterval(markSeen, 60000);
App.addListener('pause', () => { markSeen(); appVisible = false; });
App.addListener('resume', () => { appVisible = true; devices.forEach(d => { visitFrom[d.id] = store.get('bw_seen_' + d.id, null); }); render(); setTimeout(markSeen, 120000); });
setTimeout(markSeen, 120000);                           // keep the old "last seen" long enough to show this visit's card
function visitSummary(d, m) {
  const from = visitFrom[d.id], now = Date.now();
  if (!from || now - from < 8 * HOUR || store.get('bw_visit_dismiss_' + d.id, 0) === from) return null;
  const s = markRuns(histSeries(loadHist(d.id)).concat((liveBuf[d.id] || []).map(p => ({ t: p.t, v: p.v }))).filter(p => p.t >= from - 6 * HOUR).sort((a, b) => a.t - b.t), m);
  if (s.length < 20) return null;
  const sess = chargeSessions(m);
  const inWin = s.filter(p => p.t >= from);
  // drives and charges in between
  let drives = 0; for (let i = 1; i < inWin.length; i++) if (inWin[i].v >= RUN_V && inWin[i - 1].v < RUN_V && !sess.some(x => inWin[i].t >= x.start - 10 * 60000 && inWin[i].t <= x.end)) drives++;
  const charged = sess.some(x => x.end >= from || (m.chg && true));
  // quiet part: 6 h after the last drive, 12 h after a charger
  const runT = s.filter(p => p.v >= RUN_V).map(p => p.t), lastRun = t => { let b = null; for (const x of runT) { if (x <= t) b = x; else break; } return b; };
  const chgEnds = sess.map(x => x.end);
  const quiet = p => { const r = lastRun(p.t); const c = Math.max(-Infinity, ...chgEnds.filter(e => e <= p.t)); return (r == null || p.t - r >= 6 * HOUR) && (!isFinite(c) || p.t - c >= 12 * HOUR) && p.v < RUN_V; };
  const q = inWin.filter(quiet);
  const hrs = Math.round((now - from) / HOUR);
  const base = { from, hrs, drives, charged };
  if (m.chg) return { ...base, kind: 'info', title: `Away ${hrs} h · on the charger now`, line: 'The charge session below has the details.' };
  if (q.length < 10 || q[q.length - 1].t - q[0].t < 5 * HOUR) {
    const why = charged ? 'it was charged' : drives ? `it was driven ${drives === 1 ? 'once' : drives + ' times'}` : 'there wasn\'t enough quiet time';
    return { ...base, kind: 'info', title: `Away ${hrs} h`, line: `Too soon to judge drain: ${why}. Check again after a night parked.` };
  }
  const med = a => a.slice().sort((x, y) => x - y)[a.length >> 1];
  const v0 = med(q.slice(0, 5).map(p => p.v)), v1 = med(q.slice(-5).map(p => p.v));
  const s0 = socFromVolt(v0, d.type), s1 = socFromVolt(v1, d.type), span = q[q.length - 1].t - q[0].t;
  const loss = Math.max(0, s0 - s1), perDay = loss / span * DAY, mA = Math.round(perDay / 100 * batAh(d) / 24 * 1000 / 10) * 10;
  const times = perDay / 1.5;                            // normal parked loss ≈ 1–2% a day
  const high = perDay >= 4 && loss >= 2;
  const lo = q.reduce((a, p) => p.v < a.v ? p : a);
  return { ...base, kind: high ? 'warn' : 'good', title: `Parked ${Math.round(span / HOUR)} h quiet · battery ${s0}% → ${s1}%`,
    line: high ? `That's about ${times >= 2.5 ? Math.round(times) + ' times' : 'twice'} the normal drop for that long. Something may be drawing power, or the battery isn't holding its charge.` : loss < 1 ? 'No real drop. Normal for a parked truck.' : 'A normal drop for that long.',
    chips: [drives ? `${drives} drive${drives > 1 ? 's' : ''} before` : 'No drives', charged ? 'Charged in between' : null, `Lowest ${socFromVolt(lo.v, d.type)}% at ${new Date(lo.t).toLocaleTimeString([], { hour: 'numeric', minute: '2-digit' })}`, high ? `≈ ${mA} mA` : null].filter(Boolean) };
}
function renderVisit(d, m) {
  const el = $('visitCard'); const v = d && m ? visitSummary(d, m) : null;
  el.classList.toggle('hide', !v); if (!v) return;
  el.className = 'visit ' + v.kind;
  el.innerHTML = `<div class="vHead"><span>Since you last checked · ${esc(fmtWhen(v.from))}</span><button class="vX" aria-label="Dismiss">✕</button></div>
    <div class="vTitle">${esc(v.title)}</div><div class="vLine">${esc(v.line)}</div>${(v.chips || []).length ? `<div class="vChips">${v.chips.map(c => `<span>${esc(c)}</span>`).join('')}</div>` : ''}`;
  el.querySelector('.vX').onclick = () => { store.set('bw_visit_dismiss_' + d.id, v.from); render(); };
}
function renderBattery(d, m, live) {
  if (!d) { setNote('Go to Devices → Add Device.'); return; }
  const r = m.last, st = r && batteryState(d, m);
  if (r && r.starterPct != null) {
    $('starterPct').textContent = r.starterPct; $('packFill').style.height = r.starterPct + '%';
    { const sc = starterCol(r.starterPct); $('packFill').style.background = sc; $('starterPctWrap').style.color = sc; }
    $('starterState').textContent = (!live && Date.now() - r.t > 2 * 60000) ? '○ Last seen ' + ago(r.t) : starterState(d.id, r);
    $('stVolt').textContent = r.starterVolt.toFixed(2) + 'v'; $('bStPct').textContent = r.starterPct + '%';
  } else { $('bStPct').textContent = '—'; $('starterPct').textContent = '—'; $('packFill').style.height = '0'; $('starterPctWrap').style.color = 'var(--muted)'; $('starterState').textContent = '—'; $('stVolt').textContent = '—'; }
  if (!r) { ['carPct', 'carVolt', 'conf', 'temp', 'ancelPct'].forEach(k => $(k).textContent = '—'); setNote('Connecting to the starter…'); }
  else if (!live && Date.now() - r.t > 2 * 60000) {
    $('carVolt').textContent = r.volt.toFixed(2) + 'v'; $('ancelPct').textContent = r.ancelPct + '%'; $('temp').textContent = fmtT(r.tempC);
    // keep showing the last % (like Ancel), dimmed, so it's clear it isn't live
    const ls = m.lastShown;
    $('carPct').textContent = ls ? ls.soc : '—'; $('carPctWrap').style.color = 'var(--muted)'; $('carPctWrap').style.opacity = '';
    $('conf').classList.toggle('valSm', !!(ls && ls.conf && ls.conf.length > 8));
    $('carFill').style.height = ls ? ls.soc + '%' : '0'; $('carFill').style.background = ls ? ls.hex : '';
    $('carFill').style.opacity = '0.45';
    $('carState').textContent = '○ Last seen ' + ago(r.t); $('carState').style.color = 'var(--muted)';
    $('conf').textContent = ls ? ls.conf : '—'; $('conf').style.color = 'var(--muted)';
    setNote(`Reconnecting… numbers from ${ago(r.t)}`, "Stay near the truck and close the Ancel app if it's open.");
  }
  else {
    $('carVolt').textContent = r.volt.toFixed(2) + 'v'; $('ancelPct').textContent = r.ancelPct + '%'; $('temp').textContent = fmtT(r.tempC);
    let soc, col, state, dr;
    if (st.charger) {
      const c = m.chg, mins = Math.round((Date.now() - c.start) / 60000), gain = Math.round(c.est) - c.startSoc, gs = gain >= 0 ? '+' + gain : '−' + Math.abs(gain);
      soc = Math.round(c.est); col = 'var(--good)';
      state = '🔌 On charger · ' + CHG_STAGE[c.stage];
      if (c.stage === 'float') { soc = Math.max(soc, Math.round(c.est)); state = '🔌 Charger finished'; }
      if (c.stage === 'float') setNote(`${soc}% · charger finished. Real level confirmed after it rests 12–24 h`,
        `The charger dropped to its lower maintain voltage, so it sees the battery as full. On a healthy battery that's about 100%. An aging battery can look full to the charger and still settle lower once it rests, which is why the app checks again 12–24 h after you unplug. Leaving it in this mode longer only helps.`);
      else setNote(`Charging from ${c.guess ? 'about ' : ''}${c.startSoc}% · about ${gs}% in ${mins >= 60 ? Math.floor(mins / 60) + ' h ' + (mins % 60) + ' m' : mins + ' min'}`,
        `${CHG_STAGE_NOTE[c.stage]} Estimate from your ${chgAmps()} A charger on a ${batAh()} Ah battery (change both in this vehicle's Settings). After you unplug, the app waits for the battery to settle and replaces this with the real rested level.`);
      $('conf').textContent = 'Estimate'; $('conf').style.color = 'var(--warn)';
    } else if (st.charging) {
      const rests = morningRest(histSeries(loadHist(d.id))), lr = rests[rests.length - 1];
      soc = restedSoc(d); col = null;
      const trn = trips[d.id]; if (soc != null && trn && trn.startSoc != null) soc = Math.round(trn.startSoc + trn.gain);
      state = r.volt >= BOOST_V ? '⚡ Fast charging' : r.volt >= CHARGING_V ? '⚡ Charging' : r.volt >= RUN_V ? '● Running · fuel-saving' : '● Running · alternator resting';
      if (trn && trn.startSoc != null) setNote(`Driving — about ${trn.gain >= 0 ? '+' : ''}${Math.round(trn.gain)}% so far`, `Started at ${trn.startSoc}%. This is an estimate from how long the alternator has spent charging; the real number is confirmed after the truck rests.`);
      else setNote('Engine running — showing last rested level', 'Live voltage is the alternator, not the charge level, so the % shown is the last time the battery was rested.');
      $('conf').textContent = 'Held from last park'; $('conf').style.color = 'var(--muted)';
    } else if ((dr = live && powerDraw(d.id, r, m))) {
      soc = socFromVolt(dr.before, d.type); col = 'var(--warn)'; state = '⚠ Power draw';
      setNote('Something is drawing power', `Voltage fell ${dr.drop.toFixed(2)} V in the last ${Math.max(1, Math.round((r.t - dr.since) / 60000))} min — door open, lights, truck waking up, or the starter refilling itself. Showing the level from before the drop; it reads right again once things go quiet.`);
      $('conf').textContent = 'Low'; $('conf').style.color = 'var(--bad)';
    } else if (m.chgDone && st.conf !== 'High' && Date.now() - m.chgDone.end < 24 * HOUR) {
      const cd = m.chgDone, left = Math.max(5, Math.round((SETTLE_CHG - (Date.now() - cd.end)) / 60000));
      { const ch = chargeChain(m); if (ch && ch.soc > cd.soc) { cd.soc = ch.soc; cd.startSoc = Math.min(cd.startSoc, ch.startSoc); } }
      soc = cd.soc; col = null; state = '🔌 Charged · settling';
      setNote(`Settling after the charger. Real % in about ${left >= 60 ? Math.round(left / 60 * 10) / 10 + ' h' : left + ' min'}`,
        `Charged from ${cd.startSoc}% to about ${cd.soc}% (estimate). Right after charging, extra charge sits on the surface and makes the voltage read high. Once it fades, the app takes a real rested reading and replaces the estimate.`);
      $('conf').textContent = 'Settling'; $('conf').style.color = 'var(--muted)';
    } else {
      soc = st.soc; const b = band(soc); col = b.col;
      state = st.checking ? '… Checking' : b.label + (st.conf === 'High' ? ' · rested' : '');
      if (st.checking) col = 'var(--muted)';
      if (soc >= 60 && soc < 80 && st.conf === 'High') setNote('Normal range', 'Smart charging keeps the battery around 70–80% on purpose. An overnight charger top-up about once a month helps it last.');
      else setNote(st.note);
      $('conf').textContent = st.conf; $('conf').style.color = { High: 'var(--good)', Medium: 'var(--warn)', Low: 'var(--bad)' }[st.conf];
    }
    // driving: color from the last parked level, a little faded, so smart-charging dips don't flash red
    const held = col == null;
    if (held) col = soc == null ? 'var(--muted)' : band(soc).col;
    $('conf').classList.toggle('valSm', held);
    $('carPct').textContent = soc == null ? '—' : soc; $('carPctWrap').style.color = col; $('carPctWrap').style.opacity = held ? '0.75' : '';
    $('carFill').style.height = (soc || 0) + '%'; $('carFill').style.background = col; $('carFill').style.opacity = held ? '0.55' : '';
    if (soc != null) {
      const conf = $('conf').textContent, hx = band(soc).hex;
      if (!m.lastShown || m.lastShown.soc !== soc || m.lastShown.conf !== conf) { m.lastShown = { soc, conf, hex: hx }; saveMeta(d.id, m); }
    }
    $('carState').textContent = state; $('carState').style.color = held ? (r.volt >= CHARGING_V ? 'var(--good)' : 'var(--accent)') : col;
  }
  const fresh = live && r && Date.now() - r.t < 60000;
  $('packFlow').classList.toggle('on', !!(fresh && r.starterPct != null && starterCharge(d.id, r)));
  $('carFlow').classList.toggle('on', !!(fresh && st && st.charging && (st.charger || r.volt >= CHARGING_V)));
  { const tr = trips[current], w3 = (liveBuf[current] || []).filter(p => Date.now() - p.t <= 3 * 60000);
    let jumps = 0; for (let i = 1; i < w3.length; i++) if (Math.abs(w3[i].v - w3[i - 1].v) >= 0.3) jumps++;
    const started = tr && (m.cranks || []).some(c => c.t >= tr.start - 3 * 60000 && !isHookup(m, c));
    const realDrive = !!tr && (started || Date.now() - tr.start > 20 * 60000);   // a pulsing charger also jumps, so only a real start counts
    const bar = $('chgBar'), b = $('chgBtn'), drv = fresh && st && st.charging && !st.charger && !realDrive, chg = fresh && st && st.charger;
    const cd = m.chgDone, settling = !m.chg && !tr && cd && cd.soc < 100 && Date.now() - cd.end < 24 * HOUR && !(st && st.conf === 'High');
    bar.classList.toggle('hide', !(drv || chg || settling));
    b.classList.toggle('hide', !(drv || chg)); $('chgFullBtn').classList.toggle('hide', !settling);
    b.textContent = chg ? 'Not a charger? The engine is running' : '🔌 Using a plug-in charger? Tap here';
    $('chgFixBtn').classList.toggle('hide', !chg);
    if (chg) $('chgFixBtn').textContent = `Started at ${m.chg.guess ? 'about ' : ''}${m.chg.startSoc}%? Fix start`; }
  // car battery SoC tile mirrors the big number, colored like Ancel's glowing tiles
  { const pct = $('carPct').textContent, tile = $('carSocTile'), sc = pct === '—' ? null : band(+pct);
    $('carSoc2').textContent = pct === '—' ? '—' : pct + '%';
    $('carSoc2').style.color = sc ? sc.col : 'var(--muted)';
    tile.className = 'gt ' + (!sc ? 'c-conf' : sc.col === 'var(--good)' ? 'c-good' : sc.col === 'var(--warn)' ? 'c-warnT' : 'c-badT'); }
}

/* ---------- battery report card ----------
   Graded only from measured data: the starter's own 2-minute log, rested readings (engine off 2 h+, no charger),
   recorded engine starts and charger sessions. A grade with no data behind it is left blank, never guessed. */
const lerp = (x, pts) => { if (x <= pts[0][0]) return pts[0][1]; for (let i = 1; i < pts.length; i++) if (x <= pts[i][0]) { const [x0, y0] = pts[i - 1], [x1, y1] = pts[i]; return y0 + (y1 - y0) * (x - x0) / (x1 - x0); } return pts[pts.length - 1][1]; };
const letter = sc => sc >= 3.85 ? 'A' : sc >= 3.5 ? 'A−' : sc >= 3.15 ? 'B+' : sc >= 2.85 ? 'B' : sc >= 2.5 ? 'B−' : sc >= 2.15 ? 'C+' : sc >= 1.85 ? 'C' : sc >= 1.5 ? 'C−' : sc >= 1.15 ? 'D+' : sc >= 0.85 ? 'D' : sc >= 0.5 ? 'D−' : 'F';
const gradeCol = sc => sc >= 3.5 ? 'var(--good)' : sc >= 2 ? '#ffb020' : '#ff6b6b';
let reportCache = {};
function chargeSessions(m) { return [...(m.chgHist || []), ...(m.chg ? [{ start: m.chg.start, end: Date.now() }] : [])]; }
// Nissan's smart charging can run the engine with the alternator resting (about 12.0-12.6 V), which looks parked.
// A recorded engine start marks a run for sure: treat 10 min before to 20 min after each start as running.
function markRuns(s, m) {
  const cr = (m.cranks || []).filter(r => !(r.crankV != null && r.crankV >= 13.0) && crankDip(r) < 12.3).map(r => r.t);
  if (!cr.length) return s;
  return s.map(p => cr.some(t => p.t >= t - 10 * 60000 && p.t <= t + 20 * 60000) ? { t: p.t, v: Math.max(p.v, RUN_V + 0.01) } : p);
}
function restedPts(s, type, sess) {
  const n = s.length, pre = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) pre[i + 1] = pre[i] + (s[i].v >= RUN_V ? 1 : 0);
  const anyRun = (a, b) => pre[Math.min(n, Math.max(0, b))] - pre[Math.max(0, a)] > 0;
  const inChg = t => sess.some(x => t >= x.start - 10 * 60000 && t <= x.end + SETTLE_CHG);
  const out = [];
  for (let i = 2; i < n - 2; i++) {
    if (anyRun(i - 60, i + 6) || inChg(s[i].t)) continue;
    const w = s.slice(i - 2, i + 3).map(p => p.v).sort((a, b) => a - b);
    if (w[4] - w[0] > 0.15 || w[2] < 10) continue;                 // a load or a crank, not a rest
    out.push({ t: s[i].t, soc: socFromVolt(w[2], type), v: w[2] });
  }
  return out;
}
function nightlyDrain(rp, cut, type) {
  // the longest quiet stretch of each day (5 h+), straight-line fit of the voltage, turned into % with the battery
  // curve's slope at that voltage (fitting rounded %s would turn one 0.01 V step into several % a day)
  const byDay = {};
  for (let i = 0, j; i < rp.length; i = j) {
    for (j = i + 1; j < rp.length && rp[j].t - rp[j - 1].t <= 10 * 60000 && new Date(rp[j].t - 12 * HOUR).toDateString() === new Date(rp[i].t - 12 * HOUR).toDateString(); j++);   // noon to noon, so a whole night stays in one piece and days parked in a row count separately
    const seg = rp.slice(i, j); if (seg.length < 10) continue;
    const span = seg[seg.length - 1].t - seg[0].t; if (span < 5 * HOUR || seg[seg.length - 1].t < cut) continue;
    const n = seg.length, mt = seg.reduce((a, p) => a + p.t, 0) / n, mv = seg.reduce((a, p) => a + p.v, 0) / n;
    let num = 0, den = 0; seg.forEach(p => { num += (p.t - mt) * (p.v - mv); den += (p.t - mt) ** 2; });
    const vPerDay = -(num / den) * DAY, pctPerV = (socFromVolt(mv + 0.05, type) - socFromVolt(mv - 0.05, type)) / 0.1;
    const rate = Math.max(0, vPerDay * pctPerV), key = new Date(seg[seg.length - 1].t - 12 * HOUR).toDateString(), soc = socFromVolt(mv, type);
    if (!byDay[key] || span > byDay[key].span) byDay[key] = { t: seg[seg.length - 1].t, rate, span, soc, unsure: soc < 60 };
  }
  return Object.values(byDay).sort((a, b) => a.t - b.t);
}
const tempAt = (m, t) => { let best = null; (m.tempLog || []).forEach(x => { if (Math.abs(x.t - t) < 30 * 60000 && (!best || Math.abs(x.t - t) < Math.abs(best.t - t))) best = x; }); return best ? best.c : null; };
const fmtDay = t => new Date(t).toLocaleDateString([], { month: 'short', day: 'numeric' });
const fmtWhen = t => fmtDay(t) + ', ' + new Date(t).toLocaleTimeString([], { hour: 'numeric', minute: '2-digit' });
// A start is a free load test: how far the battery's voltage falls for the current drawn ≈ its internal resistance.
// The BS300's recorded current may be only part of what the starter pulls (the pack helps), so this is used as
// "compared with this battery's own usual", not as an absolute CCA number.
// Where the starter's negative lead is clamped. On a fender or frame ground the heavy current of a start also flows
// through the ground cable, so a start reads about 0.3–0.6 V lower than at the battery post: lower the lines to match.
const onChassis = d => !!(d && d.ground === 'chassis');
const weakV = d => onChassis(d) ? 9.2 : 9.6, poorV = d => onChassis(d) ? 8.6 : 9.0;
const isNissan = d => /nissan|frontier|titan|rogue|altima|sentra|maxima|murano|pathfinder|armada|kicks|versa|xterra|infiniti/i.test((d && (d.name + ' ' + (d.vehicle || ''))) || '');
// lowest voltage a start held for at least ~30 ms: testers ignore the split-second spike when the starter engages
function crankDip(r) {
  const v = r.volts || []; if (v.length < 5) return r.minV;
  let lo = Infinity; for (let i = 0; i + 5 <= v.length; i++) { const w = v.slice(i, i + 5).sort((a, b) => a - b); lo = Math.min(lo, w[2]); }
  return isFinite(lo) ? lo : r.minV;
}
function crankResist(r) {
  if (!r.volts || r.volts.length < 10 || !r.peakA || r.peakA < 60) return null;
  const pre = r.volts.slice(0, 4).slice().sort((a, b) => a - b)[1];
  if (!(pre > 11.5 && pre < 13.3)) return null;                   // not a clean rested start
  const rr = (pre - crankDip(r)) / r.peakA * 1000;                      // milliohms
  return rr >= 2 && rr < 60 ? rr : null;                            // under 2 mΩ isn't a real car battery: a bad sample
}
function strengthBase(m) {
  if (m.rBase && m.rBase >= 2) return m.rBase;
  const rs = realCranks(m).map(crankResist).filter(x => x != null);
  if (rs.length >= 5) { m.rBase = rs.slice(0, 5).sort((a, b) => a - b)[2]; return m.rBase; }
  return null;
}
function computeReport(d, m, days) {
  const h = loadHist(d.id), key = d.id + ':' + days, c = reportCache[key];
  if (c && c.synced === (h && h.synced) && Date.now() - c.at < 10 * 60000 && c.nCh === (m.chgHist || []).length && c.nCr === (m.cranks || []).length) return c.rep;
  const s = histSeries(h), sess = chargeSessions(m), cut = Date.now() - days * DAY;
  const rp = restedPts(markRuns(s, m), d.type, sess), rpw = rp.filter(p => p.t >= cut);
  const health = [], fixes = [], info = [];
  // ----- battery health: starts -----
  const cr = realCranks(m).filter(r => r.t >= cut && r.minV != null).map(r => ({ ...r, rawMin: r.minV, minV: crankDip(r), tc: r.tempC ?? tempAt(m, r.t) }));
  let crankLvl = null;
  if (cr.length) {
    const weak = cr.reduce((a, r) => r.minV < a.minV ? r : a), half = Math.floor(cr.length / 2);
    const mean = a => a.reduce((x, r) => x + r.minV, 0) / a.length;
    const slide = cr.length >= 4 ? mean(cr.slice(0, half)) - mean(cr.slice(half)) : 0;
    const W = weakV(d), P = poorV(d);
    const warmLow = cr.filter(r => r.minV < W && (r.tc == null || r.tc >= 10)).length;   // weak even when not cold
    const veryLow = cr.filter(r => r.minV < P).length;
    crankLvl = veryLow >= 2 ? 'bad' : (warmLow >= 1 || slide >= 0.3 || weak.minV < W) ? 'warn' : 'good';
    const trend = slide >= 0.3 ? 'Getting weaker' : slide <= -0.3 ? 'Improving' : 'Steady';
    const cold = weak.tc != null && weak.tc < 10 ? `, cold morning (${fmtT(weak.tc)})` : weak.tc != null ? ` (${fmtT(weak.tc)})` : '';
    health.push({ k: 'crank', icon: '⚡', label: 'Starting power', lvl: crankLvl, how: onChassis(d) ? 'Standard 9.6 V load-test line, lowered to 9.2 V because the starter is grounded to the fender or frame (the ground cable drops a few tenths during a start). Cold mornings dip lower.' : 'Standard rule: the 9.6 V line shop load testers use, measured at the battery post. Cold mornings dip lower.',  badge: crankLvl === 'good' ? 'Good' : crankLvl === 'warn' ? 'Weak' : 'Poor', val: trend,
      sub: `Weakest ${weak.minV.toFixed(2)} V held · ${fmtWhen(weak.t)}${cold}${weak.rawMin < weak.minV - 0.5 ? ` (split-second dip to ${weak.rawMin.toFixed(1)} V ignored)` : ''}`, weakT: weak.t, series: cr.map(r => ({ t: r.t, v: r.minV, weak: r.t === weak.t })) });
  } else health.push({ k: 'crank', icon: '⚡', label: 'Starting power', lvl: null, badge: '—', val: '', sub: 'No engine starts recorded yet' });
  // ----- battery health: strength (voltage drop per amp, against its own usual) -----
  let strLvl = null;
  const base = strengthBase(m), rs = cr.map(r => ({ t: r.t, rr: crankResist(r), tc: r.tc })).filter(x => x.rr != null);
  if (base && rs.length) {
    const recent = rs.slice(-3).map(x => x.rr).sort((a, b) => a - b)[Math.min(1, rs.slice(-3).length - 1)];
    const pct = Math.round(Math.min(110, base / recent * 100));
    strLvl = pct >= 85 ? 'good' : pct >= 70 ? 'warn' : 'bad';
    health.unshift({ k: 'strength', icon: '💪', label: 'Battery strength', lvl: strLvl, how: 'New method: compares this battery with its own first 5 starts. Confirm with a parts-store test before buying.',  badge: strLvl === 'good' ? 'Good' : strLvl === 'warn' ? 'Weaker' : 'Weak', val: `${pct}% of usual`,
      sub: `Measured at each start: ${recent.toFixed(1)} mΩ now vs ${base.toFixed(1)} usual. Rises as a battery wears`, series: rs.map(x => ({ t: x.t, v: Math.round(Math.min(110, base / x.rr * 100)) })) });
  } else health.unshift({ k: 'strength', icon: '💪', label: 'Battery strength', lvl: null, badge: '—', val: '', sub: `Learning its usual from the first 5 starts (${Math.min(5, realCranks(m).map(crankResist).filter(x => x != null).length)} of 5 so far)` });
  // ----- charging system (alternator + Nissan smart charging), from drive voltages -----
  const charging = [];
  {
    const drives = []; let k = 0; const inC = t => sess.some(x => t >= x.start - 10 * 60000 && t <= x.end);
    while (k < s.length) {
      if (s[k].v < RUN_V || inC(s[k].t) || s[k].t < cut) { k++; continue; }
      let j = k; while (j < s.length && (s[j].v >= RUN_V || (j + 1 < s.length && s[j + 1].v >= RUN_V && s[j].v > 12))) j++;   // brief smart-charging dips stay in the drive
      const seg = s.slice(k, j); if (seg.length >= 6) drives.push(seg); k = j;
    }
    if (drives.length) {
      const maxes = drives.map(g => Math.max(...g.map(p => p.v))), over = drives.some(g => g.some(p => p.v > 15.2));
      const noFast = maxes.filter(v => v < 13.8).length, last3 = maxes.slice(-3), stuck = last3.length >= 2 && last3.filter(v => v < 13.8).length >= 2;
      const lvl = over ? 'bad' : stuck ? 'warn' : 'good';
      charging.push({ k: 'alt', icon: '⚙️', label: 'Alternator / charging', lvl, how: 'Standard 13.5–14.8 V charging range. Can\'t check diode ripple: a shop test does that.',  badge: lvl === 'good' ? 'Good' : lvl === 'warn' ? 'Check' : 'Bad',
        val: `${drives.length} drive${drives.length > 1 ? 's' : ''}`,
        sub: over ? 'Went over 15.2 V: overcharging, likely a voltage regulator fault' : stuck ? 'Recent drives never fast-charged (14 V+). Have the alternator tested'
          : `Fast-charged to ${(() => { const lo = Math.min(...maxes.filter(v => v >= 13.8)).toFixed(1), hi = Math.max(...maxes).toFixed(1); return lo === hi ? hi : lo + '–' + hi; })()} V on ${drives.length - noFast} of ${drives.length} drives · never over 15 V` });
      // a regular alternator sits around 13.8–14.7 V; smart charging spends real time in the 13.0–13.3 V fuel-saving band
      const all = drives.flat(), saving = all.filter(p => p.v < CHARGING_V).length / all.length, nis = isNissan(d);
      const perDrive = drives.map(g => g.filter(p => p.v < CHARGING_V).length / g.length);
      const lt = m.lastTrip, ltTot = lt ? (lt.saving || 0) + (lt.charging || 0) + (lt.boost || 0) : 0;
      const tlAll = (m.tripLog || []).concat(lt && ltTot > 0 && !(m.tripLog || []).some(x => x.t === lt.end) ? [{ t: lt.end, dur: lt.dur, saveFrac: (lt.saving || 0) / ltTot }] : []);
      const tl = tlAll.filter(x => x.t >= cut && x.dur > 3 * 60000), liveSmart = tl.filter(x => x.saveFrac >= 0.2).length;
      const smart = saving >= 0.10 || perDrive.filter(x => x >= 0.2).length >= 2 || liveSmart >= 1;
      charging.push({ k: 'vvc', icon: '🔁', label: nis ? 'Nissan smart charging' : 'Charging style', lvl: null, how: 'Worked out from how much of each drive sits at 13.0–13.3 V.', 
        badge: smart ? (nis ? 'Working' : 'Smart') : (nis ? 'Not seen' : 'Regular'), val: '',
        sub: smart ? (liveSmart ? `Fuel-saving 13.0–13.3 V for ${Math.round(tl.reduce((a, x) => a + x.saveFrac, 0) / tl.length * 100)}% of your recent drives${nis ? ', as designed' : ''}` : `Switches to fuel-saving 13.0–13.3 V on ${perDrive.filter(x => x >= 0.2).length} of ${drives.length} drives${nis ? ', as designed' : ''}`)
          : `Steady ${Math.min(...maxes).toFixed(1)}–${Math.max(...maxes).toFixed(1)} V while driving: a regular alternator${nis ? '. Unusual for a Nissan with smart charging' : ''}`, smart });
    } else charging.push({ k: 'alt', icon: '⚙️', label: 'Alternator / charging', lvl: null, badge: '—', val: '', sub: 'Checked on your next drive (10 min+)' });
  }
  // ----- battery health: takes a charge -----
  const cs = [...(m.chgHist || []).filter(x => x.end >= cut), ...(m.chg ? [{ start: m.chg.start, end: Date.now(), startSoc: m.chg.startSoc, soc: Math.round(m.chg.est), pts: m.chg.pts || [], live: true }] : [])], conf = cs.filter(x => x.rested != null);
  let chgLvl = null;
  if (conf.length) {
    const best = Math.max(...conf.map(x => x.rested));
    chgLvl = best >= 88 ? 'good' : best >= 80 ? 'warn' : 'bad';
    health.push({ k: 'charge', icon: '🔋', label: 'Takes a charge', lvl: chgLvl, how: 'Standard resting-voltage tables, read 12–24 h after unplugging once the voltage stops sliding.',  badge: chgLvl === 'good' ? 'Good' : chgLvl === 'warn' ? 'Fair' : 'Poor', val: 'Fills up', sub: `Rested at ${best}% after charging`, sessions: cs });
  } else if (cs.some(x => (x.pts || []).some(p => p.s === 'a' || p.s === 'f'))) {
    chgLvl = 'good';
    health.push({ k: 'charge', icon: '🔋', label: 'Takes a charge', lvl: 'good', badge: 'Good', val: 'So far', sub: 'Charger reached absorption. Confirmed 12–24 h after unplugging', sessions: cs });
  } else health.push({ k: 'charge', icon: '🔋', label: 'Takes a charge', lvl: null, badge: '—', val: '', sub: cs.length ? 'Waiting for a rested reading after the charge' : 'Shows after a charger session', sessions: cs });
  // ----- things to fix: drain per night -----
  // quiet time only: 6 h after a drive, and 12 h after a charger (a full charge keeps easing down for many hours)
  const since = list => { const a = list.slice().sort((x, y) => x - y); return t => { let lo = 0, hi = a.length - 1, best = null; while (lo <= hi) { const mid = (lo + hi) >> 1; if (a[mid] <= t) { best = a[mid]; lo = mid + 1; } else hi = mid - 1; } return best == null ? Infinity : t - best; }; };
  const sinceDrive = since(s.filter(p => p.v >= RUN_V).map(p => p.t)), sinceChg = since(sess.map(x => x.end));
  const nights = nightlyDrain(rp.filter(p => sinceDrive(p.t) >= 6 * HOUR && sinceChg(p.t) >= 12 * HOUR), cut, d.type);
  if (nights.length) {
    const med = a => { const b = a.slice().sort((x, y) => x - y); return b.length ? b[b.length >> 1] : 0; };
    const sure = nights.filter(q => !q.unsure), typical = med((sure.length ? sure : nights).map(q => q.rate));
    nights.forEach(q => { if (q.unsure) q.rate = Math.min(q.rate, Math.max(6, typical * 2)); });   // the % reading is least precise near half charge
    const hi = x => x.rate > 4, last2 = nights.slice(-2), anyHi = nights.some(hi);   // one night's number is ±2–3%: call it high above 4%
    let status, lvl;
    if (!anyHi) { status = 'Normal'; lvl = 'good'; }
    else if (last2.length === 2 && !last2.some(hi)) { status = 'Cleared up'; lvl = 'good'; }
    else if (nights.filter(hi).length >= 0.6 * nights.length || nights.slice(-3).every(hi)) { status = 'Ongoing'; lvl = 'warn'; }
    else if (nights.filter(hi).length === 1) { status = 'Just once'; lvl = 'good'; }
    else { status = 'Comes and goes'; lvl = 'warn'; }
    const his = nights.filter(hi);
    const r = his.length ? `Lost more than normal on ${his.length} of the last ${nights.length} night${nights.length > 1 ? 's' : ''} · typical ${Math.round(typical)}% a day` : `Normal on all ${nights.length} night${nights.length > 1 ? 's' : ''} · about ${typical < 1 ? '<1' : Math.round(typical)}% a day`;
    const msg = { Normal: 'Normal for a parked truck.', 'Cleared up': 'High for a while, then normal. Looks like a one-time drain (a light or door left on).', Ongoing: `Losing charge while parked most nights. Either something is drawing power, or the battery itself loses charge (an aging battery does this). A parts-store battery test and a 2-night ${d.model || 'starter'} unplug test will tell which.`, 'Comes and goes': 'High on some nights only: something that sometimes stays on (a door, light or module).', 'Just once': `One high night (${his.length ? fmtDay(his[0].t) : ''}), the rest normal: probably something left on that night.` }[status];
    const avgR = med(nights.slice(-5).map(q => q.rate)), mA = Math.round(avgR / 100 * batAh(d) / 24 * 1000 / 10) * 10;
    fixes.push({ k: 'drain', icon: '🔌', label: 'Losing charge parked', lvl, mA, how: 'Measured only on quiet stretches: 6 h after driving and 12 h after a charger, 5 h or longer. One night is about ±2–3% a day, so the typical night counts most. A mechanic\'s draw test gives the exact mA.',  badge: status === 'Normal' ? 'Normal' : status === 'Cleared up' ? 'Cleared' : status === 'Just once' ? 'Once' : 'Watch', val: status, sub: `${r} · normal is 1–2%`, note: `${msg} Typical recent night ≈ ${mA} mA if it's a draw on a ${batAh(d)} Ah battery (a parked vehicle normally draws 20–50 mA).`, nights });
  } else fixes.push({ k: 'drain', icon: '🔌', label: 'Losing charge parked', lvl: null, badge: '—', val: '', sub: 'Needs a quiet night: 6 h after driving (12 h after a charger), then 5 h+', nights: [] });
  // ----- things to fix: got low -----
  if (rpw.length) {
    const lo = rpw.reduce((a, p) => p.soc < a.soc ? p : a), after = rp.filter(p => p.t > lo.t), cur = after.length ? after[after.length - 1].soc : lo.soc;
    const chargedSince = sess.some(x => x.start > lo.t) || cur >= lo.soc + 15;
    if (lo.soc < 50) fixes.push({ k: 'low', icon: '🪫', label: 'Got low', lvl: chargedSince ? 'good' : 'warn', badge: chargedSince ? 'Fixed' : 'Watch', val: chargedSince ? 'Charged since' : 'Still low', sub: `Down to ${lo.soc}% on ${fmtDay(lo.t)}. Under 50% wears a battery` });
    else fixes.push({ k: 'low', icon: '🪫', label: 'Stayed charged', lvl: 'good', badge: 'Good', val: '', sub: `Lowest ${lo.soc}% on ${fmtDay(lo.t)}. Never under 50%` });
  }
  // ----- info: drives -----
  const gains = []; let i = 0; const inChg = t => sess.some(x => t >= x.start - 10 * 60000 && t <= x.end);
  while (i < s.length) {
    if (s[i].v < RUN_V || inChg(s[i].t) || s[i].t < cut) { i++; continue; }
    let j = i; while (j < s.length && s[j].v >= RUN_V) j++;
    const a = s[i].t, b = s[j - 1].t;
    if (b - a >= 10 * 60000) { const bef = [...rp].reverse().find(p => p.t < a && a - p.t < 12 * HOUR), aft = rp.find(p => p.t > b && p.t - b < 12 * HOUR); if (bef && aft) gains.push(aft.soc - bef.soc); }
    i = j;
  }
  if (gains.length) { const g = gains.slice().sort((x, y) => x - y)[gains.length >> 1]; info.push({ k: 'drive', icon: '🚗', label: 'Recharges on drives', lvl: null, badge: 'Info', val: `${g >= 0 ? '+' : ''}${g}% a drive`, sub: (charging.find(c => c.k === 'vvc') || {}).smart ? 'Smart charging keeps this small. Not a battery problem' : 'Short drives only put back a little. Longer drives help' }); }
  // ----- the answer: only the battery's own health decides it -----
  let answer, why, lvl;
  const altRow = charging.find(c => c.k === 'alt'), altLvl = altRow ? altRow.lvl : null;
  if (crankLvl == null && chgLvl == null && strLvl == null) { answer = 'Need a new battery? Not enough data yet.'; why = 'It needs a few recorded starts or a charge to judge.'; lvl = 'none'; }
  else if (crankLvl === 'bad' || chgLvl === 'bad' || strLvl === 'bad') { answer = 'Need a new battery? Yes, plan to replace it.'; why = strLvl === 'bad' ? 'It has lost a lot of its starting strength.' : crankLvl === 'bad' ? 'Starts are dipping far too low.' : "It won't rest near full even after a full charge."; lvl = 'bad'; }
  else if (crankLvl === 'warn' || chgLvl === 'warn' || strLvl === 'warn') { answer = 'Need a new battery? Not yet. Get it tested.'; why = strLvl === 'warn' ? 'It is weaker than it used to be. A free load test at a parts store will confirm.' : crankLvl === 'warn' ? 'Starts are weaker than they should be. A free load test at a parts store will tell.' : "After charging it rests a bit low. A load test will tell if it's wearing out."; lvl = 'warn'; }
  else { answer = 'Need a new battery? No.'; why = crankLvl === 'good' && chgLvl === 'good' ? 'Starts are strong and it takes a full charge.' : crankLvl === 'good' ? 'Starts are strong.' : 'It takes a full charge.'; lvl = 'good'; }
  if (altLvl === 'bad' || altLvl === 'warn') why += altLvl === 'bad' ? ' Alternator: have it checked now.' : ' Alternator: worth a test.';
  const fixWarn = fixes.some(f => f.lvl === 'warn') || altLvl === 'warn';
  const chip = (lvl === 'bad' || altLvl === 'bad') ? 'bad' : (lvl === 'warn' || fixWarn) ? 'warn' : lvl === 'none' && !fixWarn ? 'none' : 'good';
  const rep = { days, answer, why, lvl, chip, health, charging, fixes, info, have: s.length > 0, weakV: weakV(d) };
  reportCache[key] = { rep, synced: h && h.synced, at: Date.now(), nCh: (m.chgHist || []).length, nCr: (m.cranks || []).length };
  return rep;
}
let reportDays = 14, rcOpen = {};
const LVL = { good: ['var(--good)', '#16352a'], warn: ['#ffb020', '#3a2c0c'], bad: ['#ff6b6b', '#3a1416'], null: ['var(--muted)', '#1c252d'], none: ['var(--muted)', '#1c252d'] };
function reportHTML(rep) {
  const seg = `<div class="rcSeg">${[7, 14].map(n => `<button data-rd="${n}" class="${n === reportDays ? 'on' : ''}">${n} days</button>`).join('')}</div>`;
  const [ac, ab] = LVL[rep.lvl], icon = { good: '✓', warn: '!', bad: '✕', none: '…' }[rep.lvl];
  const row = r => { const [c, b] = LVL[r.lvl]; const open = rcOpen[r.k];
    return `<div class="rcRow" data-rk="${r.k}"><div class="rcG" style="color:${c}">${r.icon}</div><div class="t">${esc(r.label)}<small>${esc(r.sub)}</small></div><div class="v"><span class="rcBadge" style="color:${c};background:${b}">${esc(r.badge)}</span>${r.val ? `<small>${esc(r.val)}</small>` : ''}</div><span class="rcArrow">${open ? '▾' : '▸'}</span></div>` +
      (open ? `<div class="rcMore">${r.note ? `<div class="rcNote">${esc(r.note)}</div>` : ''}${r.how ? `<div class="rcHow">How sure: ${esc(r.how)}</div>` : ''}${['drain', 'crank', 'strength'].includes(r.k) && (r.nights || r.series) ? `<canvas class="rcChart" id="rcc-${r.k}" data-h="120"></canvas>` : ''}${r.k === 'crank' && r.weakT ? `<button class="pillBtn sm" data-weak="${r.weakT}">Open weakest start ›</button>` : ''}${r.k === 'charge' ? chargeList(r.sessions) : ''}<button class="pillBtn sm" data-goto="${r.k}">Open chart ›</button></div>` : ''); };
  return `<div class="rcTop"><div class="rcBig" style="color:${ac};background:${ab}">${icon}</div><div class="rcVerdict">${esc(rep.answer)}<small>${esc(rep.why)}</small></div></div>${seg}` +
    `<div class="rcSub">Battery health</div>` + rep.health.map(row).join('') +
    `<div class="rcSub">Charging system</div>` + rep.charging.map(row).join('') +
    `<div class="rcSub">Things to fix (not the battery's fault)</div>` + rep.fixes.map(row).join('') +
    (rep.info.length ? `<div class="rcSub">Good to know</div>` + rep.info.map(row).join('') : '') +
    `<div class="rcFoot">Last ${rep.days} days, from rested readings (engine off 2 h+), recorded starts and charger sessions. Only starts and charging decide whether the battery needs replacing. Tap a row for its chart and how sure each check is. This is an early warning: confirm with a free parts-store test before buying a battery.</div>`;
}
function chargeList(cs) {
  if (!cs || !cs.length) return '';
  return `<div class="rcList">${cs.slice(-4).reverse().map(x => `<div>${fmtDay(x.start)} · ${x.startSoc}% → ${x.soc}% est.${x.live ? ' · charging now' : ''}${x.rested != null ? ` · rested ${x.rested}%` : ''}</div>`).join('')}</div>`;
}
function drawRcCharts(el, rep) {
  const all = [...rep.health, ...rep.fixes];
  const st = all.find(r => r.k === 'strength'), sc = st && st.series && el.querySelector('#rcc-strength');
  if (sc) { const { x, w, h } = setupCanvas(sc), sr = st.series, Y = v => 8 + (h - 26) * (115 - v) / 65, X = i => 14 + i * ((w - 28) / Math.max(1, sr.length - 1));
    x.strokeStyle = 'rgba(255,107,107,.6)'; x.setLineDash([3, 3]); x.beginPath(); x.moveTo(0, Y(70)); x.lineTo(w, Y(70)); x.stroke(); x.setLineDash([]); x.fillStyle = '#ff6b6b'; x.fillText('70%: replace', 4, Y(70) + 12);
    x.strokeStyle = '#2f7de1'; x.lineWidth = 2; x.beginPath(); sr.forEach((p, i) => i ? x.lineTo(X(i), Y(Math.max(50, p.v))) : x.moveTo(X(i), Y(Math.max(50, p.v)))); x.stroke();
    sr.forEach((p, i) => { x.fillStyle = '#2f7de1'; x.beginPath(); x.arc(X(i), Y(Math.max(50, p.v)), 3, 0, 7); x.fill(); }); }
  const dr = all.find(r => r.k === 'drain'), cv = dr && el.querySelector('#rcc-drain');
  if (cv) { const { x, w, h } = setupCanvas(cv), n = dr.nights.slice(-10); if (n.length) {
    const top = Math.max(8, ...n.map(q => q.rate)), bw = Math.min(34, (w - 72) / n.length - 6), Y = v => 10 + (h - 30) * (1 - v / top);
    x.strokeStyle = 'rgba(61,220,132,.6)'; x.setLineDash([3, 3]); x.beginPath(); x.moveTo(0, Y(2)); x.lineTo(w, Y(2)); x.stroke(); x.setLineDash([]);
    x.fillStyle = '#3ddc84'; x.fillText('normal (2%)', 2, Y(2) - 3);
    n.forEach((q, i) => { const bx = 62 + i * (bw + 6), c = q.rate > 4 ? '#ffb020' : '#3ddc84'; x.globalAlpha = q.unsure ? 0.45 : 1; x.fillStyle = c; x.fillRect(bx, Y(q.rate), bw, Y(0) - Y(q.rate)); x.fillText((q.unsure ? '~' : '') + Math.round(q.rate) + '%', bx + 2, Y(q.rate) - 3); x.globalAlpha = 1; x.fillStyle = '#8a9aa6'; x.fillText(new Date(q.t).getDate() + '', bx + bw / 2 - 5, h - 4); });
  } }
  const ck = all.find(r => r.k === 'crank'), cc = ck && el.querySelector('#rcc-crank');
  if (cc && ck.series) { const { x, w, h } = setupCanvas(cc), sr = ck.series;
    const lo = Math.min((rep.weakV || 9.6) - 0.4, ...sr.map(p => p.v)) - 0.1, hi = Math.max(10.6, ...sr.map(p => p.v)) + 0.1, Y = v => 8 + (h - 26) * (hi - v) / (hi - lo), X = i => 14 + i * ((w - 28) / Math.max(1, sr.length - 1));
    x.strokeStyle = 'rgba(255,107,107,.6)'; x.setLineDash([3, 3]); x.beginPath(); const WL = rep.weakV || 9.6; x.moveTo(0, Y(WL)); x.lineTo(w, Y(WL)); x.stroke(); x.setLineDash([]); x.fillStyle = '#ff6b6b'; x.fillText(WL.toFixed(1) + ' V weak line', 4, Y(WL) + 12);
    x.strokeStyle = '#2f7de1'; x.lineWidth = 2; x.beginPath(); sr.forEach((p, i) => i ? x.lineTo(X(i), Y(p.v)) : x.moveTo(X(i), Y(p.v))); x.stroke();
    sr.forEach((p, i) => { x.fillStyle = p.weak ? '#ffb020' : '#2f7de1'; x.beginPath(); x.arc(X(i), Y(p.v), p.weak ? 5 : 3, 0, 7); x.fill(); });
  }
}
function wireReport(el, rep) {
  el.querySelectorAll('[data-rd]').forEach(b => b.onclick = () => { reportDays = +b.dataset.rd; render(); });
  el.querySelectorAll('[data-rk]').forEach(r => r.onclick = () => { rcOpen[r.dataset.rk] = !rcOpen[r.dataset.rk]; render(); });
  el.querySelectorAll('[data-weak]').forEach(b => b.onclick = e => { e.stopPropagation(); crankSel = +b.dataset.weak; $('reportSheet').classList.add('hide'); $('toCranks').onclick(); });
  el.querySelectorAll('[data-goto]').forEach(b => b.onclick = e => { e.stopPropagation(); $('reportSheet').classList.add('hide');
    const k = b.dataset.goto;
    if (k === 'crank' || k === 'strength') return $('toCranks').onclick();
    // drives and charging read best as voltage; drain and levels as SoC. Then scroll up to the chart.
    metric = ['alt', 'vvc', 'drive'].includes(k) ? 'volt' : 'soc'; range = reportDays >= 14 ? 14 : 5; tab = 'history';
    document.querySelectorAll('#metricSeg button').forEach(x => x.classList.toggle('on', x.dataset.m === metric));
    document.querySelectorAll('#rangeSeg button').forEach(x => x.classList.toggle('on', +x.dataset.r === range));
    render();
    setTimeout(() => window.scrollTo({ top: Math.max(0, $('chartTitle').getBoundingClientRect().top + window.scrollY - 80), behavior: 'smooth' }), 60);
  });
  drawRcCharts(el, rep);
}
function renderReport(d, m) {
  if (!d || !m) { $('gradeChip').classList.add('hide'); $('reportSec').classList.add('hide'); $('reportHomeSec').classList.add('hide'); return; }
  const chip = $('gradeChip'), r14 = computeReport(d, m, 14);
  chip.classList.toggle('hide', !r14.have);
  chip.textContent = { good: '✓', warn: '!', bad: '✕', none: '…' }[r14.chip] + ' Report';
  chip.classList.toggle('warn', r14.chip === 'warn'); chip.classList.toggle('bad', r14.chip === 'bad'); chip.classList.toggle('ok', r14.chip === 'good');
  const rep = computeReport(d, m, reportDays);
  if (tab === 'history') { $('reportSec').classList.remove('hide'); $('reportHist').innerHTML = reportHTML(rep); wireReport($('reportHist'), rep); }
  if (tab === 'battery') {
    $('reportHomeSec').classList.toggle('hide', !r14.have);
    if (r14.have) {
      const [ac, ab] = LVL[r14.lvl], icon = { good: '✓', warn: '!', bad: '✕', none: '…' }[r14.lvl];
      const flags = [...r14.health, ...r14.charging, ...r14.fixes].filter(x => x.lvl === 'warn' || x.lvl === 'bad');
      $('reportHome').innerHTML = `<div class="rcTop"><div class="rcBig" style="color:${ac};background:${ab}">${icon}</div><div class="rcVerdict">${esc(r14.answer)}<small>${esc(r14.why)}</small></div></div>` +
        (flags.length ? flags.map(f => { const [c, b] = LVL[f.lvl]; return `<div class="rcRow" data-full="1"><div class="rcG" style="color:${c}">${f.icon}</div><div class="t">${esc(f.label)}<small>${esc(f.sub)}</small></div><div class="v"><span class="rcBadge" style="color:${c};background:${b}">${esc(f.badge)}</span></div></div>`; }).join('')
          : `<div class="rcFoot">All checks look normal for the last 14 days.</div>`) +
        `<button class="pillBtn sm" data-full="1" style="margin-top:8px">See full report ›</button>`;
      $('reportHome').querySelectorAll('[data-full]').forEach(b => b.onclick = openFullReport);
    }
  }
  if (!$('reportSheet').classList.contains('hide')) { $('reportSheetBody').innerHTML = reportHTML(rep); wireReport($('reportSheetBody'), rep); }
}
// charges confirmed under the old 4 h rule while the voltage was still settling: forget that confirmation, it'll be redone
devices.forEach(d => { try { const m = meta(d.id); let ch = false; (m.chgHist || []).forEach(h => { if (h.rested != null && h.restedT && h.restedT - h.end < 12 * HOUR) { delete h.rested; delete h.restedT; ch = true; } }); if (ch) { Object.keys(reportCache).forEach(k => delete reportCache[k]); saveMeta(d.id, m); } } catch {} });
// sessions saved before this version: join a charger pause to the charge before it right away
devices.forEach(d => { try { const m = meta(d.id); if (m.chg && !m.chg.merged) { mergeChargeSession(m); saveMeta(d.id, m); } } catch {} });
function openFullReport() { tab = 'history'; render(); setTimeout(() => { const el = $('reportSec'); window.scrollTo({ top: el.getBoundingClientRect().top + window.scrollY - 70, behavior: 'smooth' }); }, 60); }
$('gradeChip').onclick = () => { tab = 'battery'; render(); setTimeout(() => { const el = $('reportHomeSec'); window.scrollTo({ top: el.getBoundingClientRect().top + window.scrollY - 70, behavior: 'smooth' }); }, 60); };
$('toReport').onclick = openFullReport;
$('reportClose').onclick = () => $('reportSheet').classList.add('hide');
// tell the driver when the grade drops (checked after each history sync)
function checkReportAlert(id) {
  const d = dev(id), m = meta(id); if (!d) return;
  delete reportCache[id + ':14'];
  const rep = computeReport(d, m, 14); if (!rep.have) return;
  const drain = rep.fixes.find(f => f.k === 'drain'), alt = rep.charging.find(c => c.k === 'alt'), st = { lvl: rep.lvl, drain: drain ? drain.val : '', alt: alt ? alt.lvl : null }, prev = m.rcState;
  if (prev && (st.alt === 'warn' || st.alt === 'bad') && prev.alt !== st.alt) sendAlert('grade', id, m, `Charging system: ${alt.badge} · ${d.name}`, alt.sub, 12 * HOUR);
  const rank = { none: 0, good: 0, warn: 1, bad: 2 };
  if (prev && rank[st.lvl] > rank[prev.lvl]) sendAlert('grade', id, m, `${rep.answer} · ${d.name}`, rep.why, 12 * HOUR);
  else if (prev && ['Ongoing', 'Comes and goes'].includes(st.drain) && !['Ongoing', 'Comes and goes'].includes(prev.drain)) sendAlert('grade', id, m, `Power drain while parked · ${d.name}`, drain.note, 12 * HOUR);
  m.rcState = st; saveMeta(id, m);
}

/* ---------- charge session card: the estimate climbing live, voltage, and the charger's stages ---------- */
let chgEditOpen = false;
function renderChargeCard(d, m) {
  const h = m && m.chgHist && m.chgHist[m.chgHist.length - 1];
  const sess = m && m.chg ? { ...m.chg, end: null, soc: Math.round(m.chg.est) } : (h && Date.now() - (h.restedT || h.end) < 12 * HOUR ? h : null);
  $('chgSec').classList.toggle('hide', !sess);
  if (!sess) return;
  const pts = sess.pts || [], live = !!m.chg;
  $('chgWhen').textContent = fmtDT(sess.start) + (live ? '' : ' (done)');
  $('chgRange').textContent = `${sess.guess ? '~' : ''}${sess.startSoc}% → ${sess.rested != null ? sess.rested + '% rested' : Math.round(live ? m.chg.est : sess.soc) + '% est.'}`;
  const k = chgK(m);
  $('chgAcc').textContent = sess.rested != null ? `Confirmed by a rested reading: ${sess.rested}% (estimate was ${sess.soc}%).`
    : `Estimate from ${chgAmps()} A on a ${batAh()} Ah battery${Math.abs(k - 1) > 0.03 ? `, tuned ×${k.toFixed(2)} from your past charges` : ''}. Gets confirmed by a rested reading 12–24 h after unplugging.`;
  $('chgStartBtn').textContent = `Started at ${sess.guess ? 'about ' : ''}${sess.startSoc}% · edit`;
  $('chgStartBtn').classList.toggle('hide', chgEditOpen || sess.rested != null);
  $('chgEdit').classList.toggle('hide', !chgEditOpen);
  // chart
  const { x, w, h: H } = setupCanvas($('chgChart'));
  const L = 34, R = 34, T = 8, B = 18;
  const t0 = sess.start - 10 * 60000, tEnd = live ? Date.now() : (sess.restedT || sess.end), t1 = Math.max(tEnd, sess.start + 60 * 60000);
  const X = t => L + (t - t0) / (t1 - t0) * (w - L - R), Y = v => T + (100 - v) / 100 * (H - T - B), YV = v => T + (15 - Math.max(11.5, Math.min(15, v))) / 3.5 * (H - T - B);
  // stage bands
  const col = { b: 'rgba(47,125,225,.10)', a: 'rgba(224,165,38,.12)', f: 'rgba(61,220,132,.10)' }, nm = { b: 'Bulk', a: 'Absorption', f: 'Float' };
  let lastLbl = -1e9;
  for (let i = 0; i < pts.length; i++) {
    const a = pts[i], bEnd = i + 1 < pts.length ? pts[i + 1].t : (live ? Date.now() : sess.end); if (!a.s) continue;
    x.fillStyle = col[a.s]; x.fillRect(X(a.t), T, Math.max(1, X(bEnd) - X(a.t)), H - T - B);
    if ((!i || pts[i - 1].s !== a.s) && X(a.t) - lastLbl > x.measureText(nm[a.s]).width + 8) { x.fillStyle = '#8a9aa6'; x.fillText(nm[a.s], X(a.t) + 3, T + 11); lastLbl = X(a.t) + 3; }   // skip a name that would overlap the one before
  }
  x.strokeStyle = '#25313b'; x.fillStyle = '#8a9aa6'; x.lineWidth = 1;
  [25, 50, 75, 100].forEach(v => { x.beginPath(); x.moveTo(L, Y(v)); x.lineTo(w - R, Y(v)); x.stroke(); x.fillText(v + '%', 2, Y(v) + 4); });
  [12, 13, 14].forEach(v => x.fillText(v + 'V', w - R + 4, YV(v) + 4));
  // voltage
  const vp = pts.filter(p => p.v != null); if (live && m.last) vp.push({ t: m.last.t, v: m.last.volt });
  if (vp.length > 1) { x.strokeStyle = 'rgba(255,210,63,.75)'; x.lineWidth = 1.2; x.beginPath(); vp.forEach((p, i) => i ? x.lineTo(X(p.t), YV(p.v)) : x.moveTo(X(p.t), YV(p.v))); x.stroke(); }
  // rested level before, solid; estimate, dashed
  x.strokeStyle = '#3ddc84'; x.lineWidth = 2.4; x.beginPath(); x.moveTo(X(t0), Y(sess.startSoc)); x.lineTo(X(sess.start), Y(sess.startSoc)); x.stroke();
  const ep = pts.map(p => ({ t: p.t, e: p.e })); if (live) ep.push({ t: Date.now(), e: m.chg.est }); else if (sess.end) ep.push({ t: sess.end, e: sess.soc });
  x.setLineDash([5, 4]); x.beginPath(); ep.forEach((p, i) => i ? x.lineTo(X(p.t), Y(p.e)) : x.moveTo(X(p.t), Y(p.e))); x.stroke(); x.setLineDash([]);
  const lst = ep[ep.length - 1]; if (lst) { x.fillStyle = '#3ddc84'; x.beginPath(); x.arc(X(lst.t), Y(lst.e), 4, 0, 7); x.fill(); }
  if (sess.rested != null && sess.restedT) { x.fillStyle = '#fff'; x.beginPath(); x.arc(X(sess.restedT), Y(sess.rested), 4.5, 0, 7); x.fill(); x.fillText(sess.rested + '% rested', Math.min(X(sess.restedT) - 60, w - R - 70), Y(sess.rested) - 8); }
  x.fillStyle = '#8a9aa6'; const tf = t => new Date(t).toLocaleTimeString([], { hour: 'numeric', minute: '2-digit' });
  x.fillText(tf(t0), L, H - 4); const s1 = tf(t1); x.fillText(s1, w - R - x.measureText(s1).width, H - 4);
}
$('chgFullBtn').onclick = () => {   // the charger itself says full (finished / maintain): trust it until the rested reading
  const m = meta(current), cd = m.chgDone; if (!cd) return;
  cd.soc = 100; cd.full = true;
  const h = m.chgHist && m.chgHist[m.chgHist.length - 1]; if (h && h.end === cd.end) h.soc = 100;
  saveMeta(current, m); toast('Set to 100%. The rested reading 12–24 h after unplugging still has the final say'); render();
};
$('chgFixBtn').onclick = () => { $('chgStartBtn').onclick(); setTimeout(() => $('chgSec').scrollIntoView({ behavior: 'smooth', block: 'center' }), 50); };
$('chgStartBtn').onclick = () => { const m = meta(current), sess = m.chg || m.chgDone; if (!sess) return; chgEditOpen = true; $('chgStartIn').value = sess.startSoc; $('chgStartV').textContent = sess.startSoc + '%'; render(); };
$('chgStartIn').oninput = () => { $('chgStartV').textContent = $('chgStartIn').value + '%'; };
$('chgStartCancel').onclick = () => { chgEditOpen = false; render(); };
$('chgStartSave').onclick = () => { const m = meta(current); shiftChargeStart(m, +$('chgStartIn').value); saveMeta(current, m); chgEditOpen = false; toast('Start level updated'); render(); };
function renderChartCard(d, m) {
  if (!d) return;
  document.querySelectorAll('#metricSeg button').forEach(b => b.classList.toggle('on', b.dataset.m === metric));
  document.querySelectorAll('#rangeSeg button').forEach(b => b.classList.toggle('on', +b.dataset.r === range));
  $('chartTitle').textContent = 'Car battery';
  const h = drawMain($('chart'), d);
  $('chartNote').textContent = h ? (metric === 'soc' ? 'Accurate % from resting voltage (held steady while driving). Dashed = estimate while on a charger.' : 'Spikes are drives, flat stretches are parked. Red dots = engine starts.') + ` Live to now · full history synced ${ago(h.synced)}.`
    : 'History loads from the starter after it connects.';
  const lt = m.lastTrip;
  $('lastTripCard').classList.toggle('hide', !lt);
  if (lt) $('lastTrip').innerHTML = tripHtml(lt, fmtDT(lt.start));
}

/* ---------- starter tab ---------- */
function renderStarter(d, m, live) {
  const r = m && m.last;
  if (!d || !r || r.starterPct == null) { ['sPct', 'sSoc', 'sVolt', 'sTemp', 'sLastA', 'sStarts'].forEach(k => $(k).textContent = '—'); $('sState').textContent = '—'; $('sPackFill').style.height = '0'; return; }
  const sc = starterCol(r.starterPct), stale = !live && Date.now() - r.t > 2 * 60000;
  $('sPct').textContent = r.starterPct; $('sPctWrap').style.color = sc;
  $('sPackFill').style.height = r.starterPct + '%';
  $('sState').textContent = stale ? '○ Last seen ' + ago(r.t) : starterState(d.id, r);
  $('sSoc').textContent = r.starterPct + '%'; $('sVolt').textContent = r.starterVolt.toFixed(2) + 'v'; $('sTemp').textContent = fmtT(r.tempC);
  const cr = realCranks(m);
  $('sLastA').textContent = cr.length && cr[cr.length - 1].peakA != null ? cr[cr.length - 1].peakA + 'A' : '—';
  $('sStarts').textContent = cr.length || '—';
  $('sFlow').classList.toggle('on', !!(!stale && Date.now() - r.t < 60000 && starterCharge(d.id, r)));
}

function renderDrive(d, m, live) {
  const r = m && m.last, running = live && r && isRunning(m);
  if (!d || !r) { $('driveVolt').textContent = '—'; pill($('modePill'), live ? 'Waiting for reading' : 'Not connected', 'p-mute'); }
  else {
    $('driveVolt').textContent = r.volt.toFixed(2) + ' V';
    if (!running) { pill($('modePill'), 'Engine off', ''); $('modeNote').textContent = 'Start the engine to see the charging system live.'; }
    else if (r.volt >= BOOST_V) { pill($('modePill'), 'Fast charging', 'p-good'); $('modeNote').textContent = 'Alternator is pushing full charge into the battery.'; }
    else if (r.volt >= CHARGING_V) { pill($('modePill'), 'Charging', 'p-info'); $('modeNote').textContent = 'Battery is charging at a moderate rate.'; }
    else if (r.volt < 12.6) { pill($('modePill'), 'Running on battery', 'p-warn'); $('modeNote').textContent = 'Smart charging paused the alternator, so the battery is powering the truck for a bit. Normal — it switches back to charging on its own, usually within a few minutes.'; }
    else { pill($('modePill'), 'Fuel-saving mode', 'p-warn'); $('modeNote').textContent = 'Smart charging turned the alternator down to save fuel — the battery is barely charging. Normal while cruising.'; }
  }
  const cutoff = Date.now() - 15 * 60000;
  lineChart($('liveChart'), ((d && liveBuf[d.id]) || []).filter(p => p.t >= cutoff), { yMin: 11.5, yMax: 15, ticks: [12, 13, 14, 15], tickFmt: v => v + 'V',
    guides: [{ v: CHARGING_V, c: '#2ad4c6' }, { v: BOOST_V, c: '#3ddc84' }], xfmt: t => new Date(t).toLocaleTimeString([], { hour: 'numeric', minute: '2-digit' }) });
  const tr = d && trips[d.id];
  $('driveSec').classList.toggle('hide', !(running || tr));
  $('tripNow').innerHTML = tr ? '<div style="margin-top:12px">' + tripHtml(tr, 'This trip') + '</div>' : '';
  renderWake();
}

function renderHistory(d, m) {
  if (!d) return;
  const s = histSeries(loadHist(d.id)), gr = s.length ? grade(d, s, m) : null;
  if (gr) {
    $('grade').textContent = gr.g; $('grade').style.color = gr.col; $('gradeSum').textContent = gr.sum;
    $('reasons').innerHTML = gr.reasons.map(r => `<div class="reason"><b>${r[0]}</b><span>${esc(r[1])}</span></div>`).join('');
  } else { $('grade').textContent = '—'; $('gradeSum').textContent = 'Connect to load history from the starter.'; $('reasons').innerHTML = ''; }
  if (d.installed) { const mo = Math.round((Date.now() - new Date(d.installed + '-01').getTime()) / (30.44 * DAY)); $('ageText').textContent = 'Battery age ' + (mo >= 24 ? (mo / 12).toFixed(1) + ' yr' : mo + ' mo'); }
  else $('ageText').textContent = 'Set install month in Settings';
  // morning bars
  const rests = morningRest(s).slice(-14), { x, w, h } = setupCanvas($('dailyChart'));
  if (!rests.length) { x.fillStyle = '#8a9aa6'; x.fillText('No data yet', 38, h / 2); }
  else {
    const L = 38, B = 20, T = 8, lo = 11.9, hi = 12.9, bw = (w - L) / rests.length;
    const Y = v => T + (hi - Math.max(lo, Math.min(hi, v))) / (hi - lo) * (h - T - B);
    [12.0, 12.4, 12.8].forEach(v => { x.strokeStyle = '#25313b'; x.beginPath(); x.moveTo(L, Y(v)); x.lineTo(w, Y(v)); x.stroke(); x.fillStyle = '#8a9aa6'; x.fillText(v.toFixed(1) + 'V', 2, Y(v) + 4); });
    rests.forEach((r, i) => {
      const soc = socFromVolt(r.v, d.type); x.fillStyle = band(soc).hex;
      x.fillRect(L + i * bw + 3, Y(r.v), bw - 6, h - B - Y(r.v));
      if (rests.length <= 8 || i % 2 === 0) { x.fillStyle = '#8a9aa6'; x.fillText(new Date(r.t).getDate(), L + i * bw + bw / 2 - 5, h - 5); }
    });
  }
  renderCranks(d, m);
  const st = findStarts(s);
  lineChart($('startChart'), st, { yMin: 10, yMax: 12.5, ticks: [10, 11, 12], tickFmt: v => v + 'V', guides: [{ v: 10.5, c: '#ffb020' }], color: '#2ad4c6',
    marks: st.map(x => ({ t: x.t, v: x.v, c: x.v >= 10.5 ? '#3ddc84' : '#ffb020' })) });
  $('startList').innerHTML = st.length ? st.slice().reverse().slice(0, 30).map(x => `<div><span>${fmtDT(x.t)}</span><span>${x.v.toFixed(2)} V</span></div>`).join('')
    : '<div class="small">No starts found yet.</div>';
}

let crankSel = null;
// The starter logs a "start" when charger clamps go on the battery. A start that a charger session
// began right after (and no drive) is shown as the hookup, not as an engine start. A real crank pulls the
// battery down (11.8–12.5 V); a "cranking voltage" of 13 V+ means a charger was pushing, not an engine.
const isHookup = (m, r) => (r.crankV != null && r.crankV >= 13.0) || [...(m.chgLog || []), ...(m.chg ? [{ start: m.chg.start }] : [])].some(s => s.start - r.t >= -2 * 60000 && s.start - r.t <= 8 * 60000);
const realCranks = m => (m.cranks || []).filter(r => !isHookup(m, r));
function renderCranks(d, m) {
  const list = m.cranks || [];
  $('crankCard').classList.toggle('hide', !list.length);
  if (!list.length) return;
  const sel = list.find(r => r.t === crankSel) || list[list.length - 1];
  $('crankWhen').textContent = fmtDT(sel.t);
  const ok = crankDip(sel) >= weakV(d), hk = isHookup(m, sel);
  $('crankVerdict').textContent = hk ? '🔌 Charger hooked up' : ok ? '✓ Strong' : '! Weak'; $('crankVerdict').style.color = hk ? 'var(--muted)' : ok ? 'var(--good)' : 'var(--warn)';
  drawCrank($('crankChart'), sel);
  $('crankCap').textContent = `Recorded by the starter in 10 ms steps. A healthy start stays above ${weakV(d).toFixed(1)} V${onChassis(d) ? ' (fender or frame ground)' : ''}.`;
  $('crankList').innerHTML = list.slice().reverse().map(r => `<div class="crankItem${r.t === sel.t ? ' sel' : ''}" data-t="${r.t}">
    <div class="secHead"><span>${fmtDT(r.t)}</span><span style="color:${isHookup(m, r) ? 'var(--muted)' : crankDip(r) >= weakV(d) ? 'var(--good)' : 'var(--warn)'}">${isHookup(m, r) ? '🔌 Charger hooked up' : crankDip(r) >= weakV(d) ? '✓ Strong' : '! Weak'} ›</span></div>
    <div class="g3"><div class="gt c-good"><div class="lbl">Discharge current</div><div class="v">${r.peakA != null ? r.peakA + 'A' : '—'}</div></div>
    <div class="gt c-temp"><div class="lbl">Lowest held</div><div class="v">${crankDip(r).toFixed(2)}v</div></div>
    <div class="gt c-volt"><div class="lbl">Cranking voltage</div><div class="v">${r.crankV != null ? r.crankV.toFixed(2) + 'v' : '—'}</div></div></div></div>`).join('');
  $('crankList').querySelectorAll('[data-t]').forEach(el => el.onclick = () => { crankSel = +el.dataset.t; render(); window.scrollTo({ top: $('crankCard').offsetTop - 70, behavior: 'smooth' }); });
}
function renderHomeCrank(d, m) {
  const list = m ? realCranks(m) : [], sel = list[list.length - 1];
  if (!sel) { setupCanvas($('homeCrank')); $('homeCrankNote').textContent = 'Recorded starts load from the starter after it connects.'; return; }
  drawCrank($('homeCrank'), sel);
  $('homeCrankNote').textContent = `${fmtDT(sel.t)} · ${sel.peakA != null ? sel.peakA + ' A · ' : ''}held ${crankDip(sel).toFixed(2)} V · ${crankDip(sel) >= weakV(d) ? 'strong start' : 'weak start'}`;
}
function drawCrank(canvas, sel) {
  // voltage (left axis) and starter-pack current (right axis), 10 ms per sample, like Ancel's
  const { x, w, h } = setupCanvas(canvas);
  const L = 34, R = 40, T = 8, B = 20, n = Math.max(sel.volts.length, sel.amps.length), secs = n / 100;
  const X = i => L + i / Math.max(1, n - 1) * (w - L - R);
  const vLo = 8, vHi = 16, aHi = Math.max(100, Math.ceil(((sel.peakA || 0) * 1.15) / 100) * 100);
  const YV = v => T + (vHi - Math.max(vLo, Math.min(vHi, v))) / (vHi - vLo) * (h - T - B);
  const YA = a => T + (1 - Math.min(1, a / aHi)) * (h - T - B);
  x.fillStyle = '#8a9aa6';
  [8, 10, 12, 14, 16].forEach(v => { x.strokeStyle = '#25313b'; x.beginPath(); x.moveTo(L, YV(v)); x.lineTo(w - R, YV(v)); x.stroke(); x.fillText(v + 'V', 2, YV(v) + 4); });
  [0, aHi / 2, aHi].forEach(a => x.fillText(Math.round(a) + 'A', w - R + 4, YA(a) + 4));
  for (let s0 = 0; s0 <= secs; s0++) x.fillText(s0 + 's', X(s0 * 100) - 6, h - 5);
  const area = (pts, Y, col) => { if (!pts.length) return; x.beginPath(); x.moveTo(X(0), h - B); pts.forEach((p, i) => x.lineTo(X(i), Y(p))); x.lineTo(X(pts.length - 1), h - B); x.closePath(); x.fillStyle = col; x.fill(); };
  area(sel.volts, YV, 'rgba(56,189,248,.28)'); area(sel.amps, YA, 'rgba(255,165,61,.28)');
  x.lineWidth = 2;
  x.strokeStyle = '#ffa53d'; x.beginPath(); sel.amps.forEach((a, i) => i ? x.lineTo(X(i), YA(a)) : x.moveTo(X(i), YA(a))); x.stroke();
  x.strokeStyle = '#38bdf8'; x.beginPath(); sel.volts.forEach((v, i) => i ? x.lineTo(X(i), YV(v)) : x.moveTo(X(i), YV(v))); x.stroke();
  x.lineWidth = 1;
}

function renderGarage() {
  $('garageList').innerHTML = devices.length ? devices.map(d => {
    const m = meta(d.id), r = m.last, st = r && batteryState(d, m), live = conns.has(d.id);
    let stat = 'No reading yet', col = 'var(--muted)';
    if (r) { if (st.charging) { stat = 'Engine running'; col = 'var(--accent)'; } else { const b = band(st.soc); stat = st.soc + '% · ' + b.short; col = b.col; } }
    return `<div class="devCard" data-open="${d.id}">
      <div class="info"><span class="model">${esc(d.model || 'Ancel')}</span>
        <div class="nm">${esc(d.name)}</div><div class="sn">Serial No.: ${serial(d.id).replace(/:/g, '')}</div>
        <div class="stat"><span style="color:${col}">${stat}</span> <span class="muted">· ${live ? '● Live' : r ? ago(r.t) : 'Not connected'}${r && r.starterPct != null ? ' · starter ' + r.starterPct + '%' : ''}</span></div></div>
      <div class="devImg"></div>
      <div class="devChk">${d.id === current ? '✓' : '›'}</div></div>`;
  }).join('') : '<div class="sec"><b>No devices yet</b><p class="small">Tap “Add Device”, stand by the vehicle, and pick its starter.</p></div>';
  document.querySelectorAll('[data-open]').forEach(b => b.onclick = () => { select(b.dataset.open); tab = 'battery'; render(); });
}

/* ---------- settings tab ---------- */
function renderSettings() {
  if (!editing || !dev(editing)) editing = current || (devices[0] && devices[0].id) || null;
  $('vehTabs').innerHTML = devices.map(d => `<button data-v="${d.id}" class="${d.id === editing ? 'on' : ''}">${esc(d.name)}</button>`).join('');
  $('vehTabs').querySelectorAll('[data-v]').forEach(b => b.onclick = () => { editing = b.dataset.v; fillEdit(); renderSettings(); });
  $('editCard').classList.toggle('hide', !editing);
  if (editing && $('nameIn').dataset.for !== editing) fillEdit();
  $('wakeAutoIn').value = wakeMode();
  $('glanceAutoIn').value = store.get('bw_glance_auto', true) ? '1' : '0';
  document.querySelectorAll('#unitSeg button').forEach(b => b.classList.toggle('on', b.dataset.u === store.get('bw_unit', 'F')));
  fillAlerts();
  $('ver').textContent = 'v' + APP_VERSION;
}
function fillEdit() {
  const d = dev(editing); if (!d) return;
  $('editTitle').textContent = d.name; $('editSerial').textContent = 'Serial ' + serial(d.id);
  $('nameIn').value = d.name; $('nameIn').dataset.for = d.id; $('typeIn').value = d.type || 'flooded'; $('installIn').value = d.installed || ''; $('chgAmpsIn').value = String(chgAmps(d)); $('batAhIn').value = String(batAh(d)); $('groundIn').value = d.ground || 'post';
  $('delConfirm').classList.add('hide'); $('delBtn').classList.remove('hide');
}
document.querySelectorAll('#unitSeg button').forEach(b => b.onclick = () => { store.set('bw_unit', b.dataset.u); render(); });
function fillAlerts() {
  $('alLo').value = alLo(); $('alHi').value = alHi(); $('alLoV').textContent = alLo() + '%'; $('alHiV').textContent = alHi() + '%';
  Object.keys(AL_DEF).forEach(k => $('al_' + k).value = alOn(k) ? '1' : '0'); $('bgIn').value = store.get('bw_bg', true) ? '1' : '0';
}
$('alLo').oninput = () => { if (+$('alLo').value >= +$('alHi').value) $('alLo').value = +$('alHi').value - 5; store.set('bw_al_lo', +$('alLo').value); fillAlerts(); };
$('alHi').oninput = () => { if (+$('alHi').value <= +$('alLo').value) $('alHi').value = +$('alLo').value + 5; store.set('bw_al_hi', +$('alHi').value); fillAlerts(); };
Object.keys(AL_DEF).forEach(k => $('al_' + k).onchange = () => { store.set('bw_al_' + k, $('al_' + k).value === '1'); if ($('al_' + k).value === '1') notifySetup(); });
$('bgIn').onchange = () => { store.set('bw_bg', $('bgIn').value === '1'); updateBg(); };
$('chgAmpsIn').onchange = () => { const d = dev(editing); if (!d) return; d.chgAmps = +$('chgAmpsIn').value; store.set('bw_devices', devices); render(); };
$('groundIn').onchange = () => { const d = dev(editing); if (!d) return; d.ground = $('groundIn').value; store.set('bw_devices', devices); Object.keys(reportCache).forEach(k => delete reportCache[k]); toast(d.ground === 'chassis' ? 'Weak-start line set to 9.2 V for this vehicle' : 'Weak-start line set to 9.6 V for this vehicle'); render(); };
$('batAhIn').onchange = () => { const d = dev(editing); if (!d) return; d.batAh = +$('batAhIn').value; store.set('bw_devices', devices); Object.keys(reportCache).forEach(k => delete reportCache[k]); render(); };
$('chgBtn').onclick = () => {
  const id = current, m = meta(id); if (!m.last) return;
  if (m.chg) {                       // it's the engine after all
    m.chgLog = (m.chgLog || []).filter(x => x.start !== m.chg.start); m.chg = null; m.chgVeto = true; m.lastCharging = Date.now();
    toast('OK, treating it as the engine running');
  } else {                           // a drive that is really a charger
    const tr = trips[id]; startCharger(id, m, Date.now(), { manual: true, start: tr ? tr.start : Date.now(), startSoc: tr ? tr.startSoc : null });
    delete trips[id]; m.lastCharging = 0; m.chgVeto = false;
    toast('Charger mode on. Set your charger amps in Settings');
  }
  saveMeta(id, m); updateWake(); render();
};
$('toStarter').onclick = () => { tab = 'starter'; render(); window.scrollTo(0, 0); };
$('toCranks').onclick = () => { tab = 'history'; render(); setTimeout(() => { const c = $('crankCard'); if (!c.classList.contains('hide')) window.scrollTo({ top: c.offsetTop - 70, behavior: 'smooth' }); }, 50); };
$('sLastTile').onclick = $('toCranks').onclick;

function select(id) { current = id; store.set('bw_current', id); }

/* ---------- settings / edit ---------- */
function openEdit(id) {
  if (!dev(id)) return; editing = id; tab = 'settings'; fillEdit(); render(); window.scrollTo(0, 0);
}
$('saveBtn').onclick = () => { const d = dev(editing); if (!d) return; d.name = $('nameIn').value.trim() || d.name; d.type = $('typeIn').value; d.installed = $('installIn').value || null; store.set('bw_devices', devices); fillEdit(); toast('Saved'); render(); };
$('delBtn').onclick = () => { const d = dev(editing); $('delQ').textContent = 'Remove ' + d.name + '?'; $('delConfirm').classList.remove('hide'); $('delBtn').classList.add('hide'); };
$('delNo').onclick = () => { $('delConfirm').classList.add('hide'); $('delBtn').classList.remove('hide'); };
$('delYes').onclick = async () => {
  const id = editing; await disconnectDev(id);
  devices = devices.filter(d => d.id !== id); store.set('bw_devices', devices); ['bw_meta_', 'bw_hist_'].forEach(k => store.del(k + id));
  if (current === id) select(devices[0] ? devices[0].id : null);
  editing = null; $('nameIn').dataset.for = ''; toast('Vehicle removed'); render();
};
$('wakeAutoIn').onchange = () => { store.set('bw_wake_mode', $('wakeAutoIn').value); updateWake(); };
$('glanceAutoIn').onchange = () => { store.set('bw_glance_auto', $('glanceAutoIn').value === '1'); glanceForceClose = true; updateGlance(); };

/* ---------- Bluetooth ---------- */
const conns = new Map();       // id -> {timer, hist...}
const status = {};
const liveBuf = {};
let bleReady = false;
async function ensureBle() {
  if (bleReady) return true;
  try { await BleClient.initialize({ androidNeverForLocation: false }); bleReady = true; }
  catch (e) { toast('Bluetooth permission is needed: ' + (e.message || e), 5000); return false; }
  try { if (!(await BleClient.isEnabled())) { await BleClient.requestEnable(); } } catch {}
  return true;
}

/* ---------- plug-in battery charger ----------
   A parked battery's voltage never climbs by itself. When it rises steadily (no jumps, no Nissan
   smart-charging flips, under 14 V) it's a charger, not the alternator. Voltage can't give the % while a
   charger is pushing, so the level is estimated from the charger's amps and time, capped by the
   charger's stage (bulk → absorption → float), and confirmed by a real rested reading afterwards. */
const CHG_EFF = 0.85, ABSORB_V = 14.1, SETTLE_CHG = 12 * HOUR;   // after a long charge the voltage keeps easing down for 12–24 h
// learned correction: each time a charge is followed by a real rested reading, the estimate is nudged toward it
const chgK = m => (m && m.chgK) || 1;
const absorbFloor = d => chgAmps(d) / batAh(d) > 0.25 ? 70 : 80;
function calibrateCharge(m, restedSoc) {
  const h = m.chgHist && m.chgHist[m.chgHist.length - 1];
  if (!h || h.rested != null) return;
  h.rested = restedSoc; h.restedT = Date.now();
  const est = h.soc - h.startSoc, act = restedSoc - h.startSoc;
  if (h.capped || h.guess || est < 5) return;     // capped by a stage or unsure start: nothing to learn
  const ratio = Math.min(1.5, Math.max(0.5, act / est));
  m.chgK = Math.min(1.6, Math.max(0.5, chgK(m) * (0.5 + 0.5 * ratio)));
}
function shiftChargeStart(m, newStart) {
  const c = m.chg || null, cd = m.chgDone, h = m.chgHist && m.chgHist[m.chgHist.length - 1];
  const target = c || cd; if (!target) return;
  const delta = newStart - target.startSoc, cap = c ? (c.stage === 'bulk' ? 85 : c.stage === 'absorb' ? 99 : 100) : 100;
  const fix = v => Math.max(0, Math.min(cap, v + delta));
  if (c) { c.est = fix(c.est); (c.pts || []).forEach(p => p.e = Math.round(fix(p.e) * 10) / 10); c.startSoc = newStart; c.guess = false; }
  else {
    cd.soc = Math.round(fix(cd.soc)); cd.startSoc = newStart;
    if (h && h.start === cd.start) { h.soc = cd.soc; h.startSoc = newStart; h.guess = false; h.pts.forEach(p => p.e = Math.round(fix(p.e) * 10) / 10); }
  }
}
// per vehicle (set in that vehicle's settings); older installs fall back to the one shared setting
const chgAmps = (d = dev(current)) => +((d && d.chgAmps) || store.get('bw_chg_amps', 10)), batAh = (d = dev(current)) => +((d && d.batAh) || store.get('bw_bat_ah', 60));
const CHG_STAGE = { bulk: 'Bulk', absorb: 'Absorption', float: 'Float' };
const CHG_STAGE_NOTE = { bulk: 'Charger is pushing its full current. The battery takes charge fast in this stage, up to about 80%.',
  absorb: 'Charger is holding a high voltage while the current tapers off. Roughly 80–95%.',
  float: 'Charger dropped to a maintenance voltage: it considers the battery full.' };
// Smart chargers finish, rest, then pulse again (maintenance). If a new charge shows up within 2 h of the last one
// ending, with no drive in between, it's the same charge: carry on with its start level, climb and log.
function realStartBetween(m, a, b) {
  return (m.cranks || []).some(r => r.t > a && r.t < b && !(r.crankV != null && r.crankV >= 13.0) && crankDip(r) < 12.3);
}
// Charger sessions with no engine start between them (charger resting, unplugged and clamped back on) are one charge:
// the level is the best any of them reached, starting from the first one's start.
function chargeChain(m) {
  const H = m.chgHist || []; if (!H.length) return null;
  let i = H.length - 1, best = H[i].soc || 0;
  while (i > 0 && H[i].start - H[i - 1].end <= 2 * HOUR && !realStartBetween(m, H[i - 1].end, H[i].start)) { i--; best = Math.max(best, H[i].soc || 0); }
  return { soc: best, startSoc: H[i].startSoc, start: H[i].start };
}
function mergeChargeSession(m) {
  const c = m.chg, h = m.chgHist && m.chgHist[m.chgHist.length - 1];
  if (!c || c.merged || !h || h.start >= c.start) return;
  c.merged = true;
  let hh = h;
  while (hh && hh.start < c.start && c.start - hh.end <= 2 * HOUR && !realStartBetween(m, hh.end, c.start)) {
    c.absorbed = (c.absorbed || []).concat(m.chgHist.pop());
    c.start = hh.start; c.startSoc = hh.startSoc; c.guess = hh.guess;
    c.pts = (hh.pts || []).concat(c.pts || []);
    c.est = Math.max(c.est, hh.soc || 0);
    if (hh.soc >= 95) c.stage = 'float';
    hh = m.chgHist[m.chgHist.length - 1];
  }
  m.chgDone = null;
}
function startCharger(id, m, now, opts = {}) {
  const d = dev(id), start = opts.start || now;
  // level just before the charger went on: the lowest reading in the 30 min before it, if no drive in the 2 h before that
  const prevRun = m.lastTrip ? m.lastTrip.end : 0;
  const pre = [...(liveBuf[id] || []), ...histSeries(loadHist(id))].filter(p => p.t <= start + 60000 && start - p.t <= 30 * 60000 && p.v > 10 && p.v < RUN_V);
  let soc = null, guess = false;
  if (pre.length >= 2 && start - prevRun > 2 * HOUR) soc = socFromVolt(Math.min(...pre.map(p => p.v)), d ? d.type : undefined);
  if (soc == null) {   // no clean reading right before hookup: best available guess, marked so the screen says "about"
    guess = true;
    const lt = m.lastTrip;
    soc = (lt && start - lt.end < 2 * HOUR && lt.startSoc != null) ? Math.round(lt.startSoc + (lt.gain || 0))
      : (m.chgDone && m.chgDone.soc) ?? (d && restedSoc(d)) ?? opts.startSoc ?? (m.lastShown && m.lastShown.soc) ?? 70;
  }
  soc = Math.max(0, Math.min(100, soc));
  m.chg = { start, lastT: now, startSoc: soc, est: soc, peak: 0, stage: 'bulk', manual: !!opts.manual, guess, pts: [], absSince: 0 };
  m.chgLog = (m.chgLog || []).concat({ start }).slice(-20);
  // catch up the time already spent on the charger (switched on by hand after it was mistaken for a drive)
  if (now - start > 60000) m.chg.est = Math.min(85, soc + chgAmps(d) * CHG_EFF * chgK(m) * ((now - start) / HOUR) / batAh(d) * 100);
  m.chg.pts.push({ t: start, e: soc, v: null, s: 'b' });
  mergeChargeSession(m);
}
function endCharger(m, t) {
  const c = m.chg; if (!c) return;
  m.chgDone = { start: c.start, end: t, startSoc: c.startSoc, soc: Math.round(c.est) };
  m.chgHist = (m.chgHist || []).concat({ start: c.start, end: t, startSoc: c.startSoc, soc: Math.round(c.est), guess: c.guess,
    capped: c.stage !== 'bulk' || c.est >= 85, pts: c.pts || [] }).slice(-6);
  const lg = m.chgLog && m.chgLog[m.chgLog.length - 1]; if (lg && lg.start === c.start) lg.end = t;
  m.lastCharging = t; m.chgEnd = t;   // surface charge: rested reading only after it settles, like after a drive
  m.chg = null;
}
function trackCharger(id, r, m) {
  const now = r.t, buf = (liveBuf[id] || []).concat({ t: now, v: r.volt });
  if (m.chg && !m.chg.merged) mergeChargeSession(m);
  const c = m.chg;
  if (c) {
    if (now - c.lastT > 30 * 60000 && r.volt < RUN_V) { endCharger(m, c.lastT); return false; }   // app was away; charger long gone
    const dt = Math.min(15000, now - c.lastT); c.lastT = now;
    // in its first 15 min, a "charger" reading well under any charger's voltage twice in a row was never a charger
    // (odd readings on connect): drop it as if it never happened, giving back any charge it absorbed
    if (!c.manual && now - c.start < 15 * 60000) {
      c.lowN = r.volt < 12.6 ? (c.lowN || 0) + 1 : 0;
      if (c.lowN >= 2) {
        m.chgLog = (m.chgLog || []).filter(x => x.start !== c.start); m.chg = null;
        if (c.absorbed) { m.chgHist = (m.chgHist || []).concat(c.absorbed.reverse()); const l = m.chgHist[m.chgHist.length - 1]; m.chgDone = { start: l.start, end: l.end, startSoc: l.startSoc, soc: l.soc }; }
        delete trips[id]; return false;
      }
    }
    if (!c.manual && !c.auto) {   // turned out to be the engine: Nissan smart charging flips 0.3 V+ every few seconds
      const w = buf.filter(p => now - p.t <= 120000); let flips = 0;
      for (let i = 1; i < w.length; i++) if (Math.abs(w[i].v - w[i - 1].v) >= 0.3) flips++;
      if (flips >= 3) { m.chgLog = (m.chgLog || []).filter(x => x.start !== c.start); m.chg = null; m.chgVeto = true;
        if (c.absorbed) { m.chgHist = (m.chgHist || []).concat(c.absorbed.reverse()); const l = m.chgHist[m.chgHist.length - 1]; m.chgDone = { start: l.start, end: l.end, startSoc: l.startSoc, soc: l.soc }; }
        return false; }
    }
    // unplugged: voltage falling steadily for 4 min and back under 13 V
    const w4 = buf.filter(p => now - p.t <= 4 * 60000);
    if (r.volt < RUN_V && w4.length >= 6 && w4[0].t <= now - 3 * 60000 && w4[0].v - r.volt >= 0.08 && w4.every((p, i) => !i || p.v <= w4[i - 1].v + 0.02)) {
      endCharger(m, w4[0].t); return false;
    }
    // or: under 13 V for 5 minutes and not climbing (right after a charger shuts off the voltage drops, then levels out)
    const w5 = buf.filter(p => now - p.t <= 5 * 60000);
    if (r.volt < RUN_V && w5.length >= 5 && w5[0].t <= now - 4 * 60000 && w5.every(p => p.v < RUN_V) && r.volt <= w5[0].v + 0.02) {
      const lastHi = buf.slice().reverse().find(p => p.v >= RUN_V); endCharger(m, lastHi ? lastHi.t : w5[0].t); return false;
    }
    c.peak = Math.max(c.peak, r.volt);
    if (c.stage !== 'float') c.stage = r.volt >= ABSORB_V ? 'absorb' : (c.peak >= ABSORB_V && r.volt <= c.peak - 0.4 && r.volt >= 12.9) ? 'float' : c.stage === 'absorb' ? 'absorb' : 'bulk';
    const dv = dev(id);
    let g = chgAmps(dv) * CHG_EFF * chgK(m) * (dt / HOUR) / batAh(dv) * 100;
    c.absSince = c.stage === 'absorb' ? (c.absSince || now) : 0;
    if (c.stage === 'bulk') { if (c.est < 85) c.est = Math.min(85, c.est + g); }
    else if (c.stage === 'absorb') {
      // a smart charger only switches to absorption once the battery is mostly full (about 80%; sooner with a big charger
      // on a small battery). After 5 steady minutes there, the estimate can't sensibly be lower than that.
      if (now - c.absSince > 5 * 60000) c.est = Math.max(c.est, absorbFloor(dv));
      c.est = Math.min(99, c.est + g * Math.max(0.1, (100 - c.est) / 20));
    }
    else c.est = Math.min(100, Math.max(c.est, 97) + dt / (30 * 60000));
    c.pts = c.pts || [];
    const lp = c.pts[c.pts.length - 1];
    if (!lp || now - lp.t >= 2 * 60000) { c.pts.push({ t: now, e: Math.round(c.est * 10) / 10, v: r.volt, s: c.stage[0] }); if (c.pts.length > 400) c.pts.splice(1, 1); }
    return true;
  }
  if (m.chgVeto) { if (!isRunning(m) && !trips[id] && r.volt < 12.9) m.chgVeto = false; return false; }
  if (isRunning(m) || trips[id] || r.volt < 12.7 || r.volt >= ABSORB_V) return false;
  const w = buf.filter(p => now - p.t <= 10 * 60000);
  if (w.length < 6) return false;
  const lo = Math.min(...w.map(p => p.v)), tail = w.slice(-4);
  let step = 0; for (let i = 1; i < tail.length; i++) step = Math.max(step, Math.abs(tail[i].v - tail[i - 1].v));
  if (r.volt - lo >= 0.15 && step < 0.1 && tail[tail.length - 1].v >= tail[0].v - 0.01) {
    // Nissan's fuel-saving mode also rises smoothly at 13.0-13.8 V. If we reconnected mid-drive that looks just like
    // a charger, so first read the starter's start records for this connection: an engine start means alternator.
    const cn = conns.get(id);
    if (!cn || !m.crankFetchedAt || m.crankFetchedAt < cn.since) return false;
    if (crankedSinceRest(id, m, w[0].t)) return false;
    startCharger(id, m, now); return true;
  }
  return false;
}
/* ---------- alerts (phone notifications) ---------- */
let notifyReady = null;
async function notifySetup() {
  if (notifyReady) return notifyReady;
  notifyReady = (async () => {
    try { const p = await LocalNotifications.checkPermissions(); if (p.display !== 'granted') await LocalNotifications.requestPermissions(); } catch {}
    try { await LocalNotifications.createChannel({ id: 'alerts', name: 'Battery alerts', description: 'Low battery, charger done, weak start', importance: 4, vibration: true }); } catch {}
  })();
  return notifyReady;
}
let notifId = Math.floor(Date.now() / 1000) % 100000;
// key: one alert per kind per vehicle; gap: minimum time before the same alert repeats (0 = every event)
async function sendAlert(kind, id, m, title, body, gap = 12 * HOUR) {
  if (!alOn(kind)) return;
  const sent = m.alSent || {};
  if (gap && sent[kind] && Date.now() - sent[kind] < gap) return;
  sent[kind] = Date.now(); m.alSent = sent; saveMeta(id, m);
  await notifySetup();
  try { await LocalNotifications.schedule({ notifications: [{ id: ++notifId, title, body, channelId: 'alerts', smallIcon: 'ic_stat_bw' }] }); } catch {}
  if (id === current) toast(title);
}
const rearm = (m, kind) => { if (m.alSent && m.alSent[kind]) delete m.alSent[kind]; };
function checkAlerts(id, r, m) {
  const d = dev(id); if (!d) return;
  const nm = d.name || 'Vehicle', st = batteryState(d, m);
  if (m.chg) {
    if (m.chg.est >= alHi() && !m.chg.alHi) { m.chg.alHi = true; sendAlert('full', id, m, `Charged to about ${Math.round(m.chg.est)}% · ${nm}`, 'Your plug-in charger has the battery near your charged level.', 0); }
    if (m.chg.stage === 'float' && !m.chg.alF) { m.chg.alF = true; sendAlert('chgdone', id, m, `Charger finished · ${nm}`, 'The charger dropped to float, so it sees the battery as full. Safe to unplug.', 0); }
  }
  if (st && !st.charging && st.conf !== 'Low') {
    if (st.soc < alLo()) sendAlert('low', id, m, `Car battery ${st.soc}% · ${nm}`, `Below your ${alLo()}% warning. A charger top-up or a longer drive will help.`);
    else if (st.soc >= alLo() + 5) rearm(m, 'low');
  }
  if (powerDraw(id, r, m)) sendAlert('draw', id, m, `Power draw · ${nm}`, 'The battery is dropping while parked. Check for a door, light, or accessory left on.', 2 * HOUR);
  if (r.starterPct != null) {
    if (r.starterPct < 30 && !starterCharge(id, r)) sendAlert('starter', id, m, `Starter pack ${r.starterPct}% · ${nm}`, 'Your jump starter is getting low. Charge it so it is ready when you need it.');
    else if (r.starterPct >= 40) rearm(m, 'starter');
  }
}
/* background monitoring: a foreground service keeps the app (and its Bluetooth link) alive with the screen off */
let bgOn = false, bgBody = '';
async function updateBg() {
  const want = store.get('bw_bg', true) && devices.length > 0;
  try {
    if (want) {
      const d = dev(current), m = d && meta(d.id), ls = m && m.lastShown;
      const body = d ? `${d.name}${ls ? ' · car battery ' + ls.soc + '%' : ''}${m && m.last && m.last.starterPct != null ? ' · starter ' + m.last.starterPct + '%' : ''}` : 'Watching your batteries';
      if (!bgOn) {
        await notifySetup();
        try { await ForegroundService.createNotificationChannel({ id: 'monitor', name: 'Monitoring', description: 'Keeps Battery Watch running for alerts', importance: 2 }); } catch {}
        await ForegroundService.startForegroundService({ id: 4242, title: 'Battery Watch is watching', body, smallIcon: 'ic_stat_bw', notificationChannelId: 'monitor', silent: true, serviceType: 16 });
        bgOn = true; bgBody = body;
      } else if (body !== bgBody) {
        await ForegroundService.updateForegroundService({ id: 4242, title: 'Battery Watch is watching', body, smallIcon: 'ic_stat_bw', notificationChannelId: 'monitor', silent: true, serviceType: 16 });
        bgBody = body;
      }
    } else if (bgOn) { await ForegroundService.stopForegroundService(); bgOn = false; }
  } catch {}
}
// Keep the phone's own top bar (time, signal, battery) showing, with light icons on our dark screen
try { SystemBars.setStyle({ style: SystemBarsStyle.Dark }).catch(() => {}); SystemBars.show().catch(() => {}); } catch {}
App.addListener('resume', () => { try { SystemBars.setStyle({ style: SystemBarsStyle.Dark }).catch(() => {}); SystemBars.show().catch(() => {}); } catch {} });
let lastAutoChk = 0;
function onReading(id, r) {
  const m = meta(id); r.t = Date.now();
  if (m.last && r.t - m.last.t > 10 * 60000 && !(m.gap && !m.gap.done)) m.gap = { from: m.last.t, to: r.t };
  m.last = r;
  const onCharger = trackCharger(id, r, m);
  if (!onCharger && r.volt >= RUN_V && (isRunning(m) || chargingCount(id, r.t) >= 3)) m.lastCharging = r.t;   // this reading makes 4
  if (r.tempC != null && (m.maxTemp == null || r.tempC > m.maxTemp)) m.maxTemp = r.tempC;
  if (r.tempC != null) { const tl = m.tempLog || (m.tempLog = []); if (!tl.length || r.t - tl[tl.length - 1].t >= 15 * 60000) { tl.push({ t: r.t, c: r.tempC }); if (tl.length > 1400) tl.splice(0, tl.length - 1400); } }
  trackTrip(id, r, m); saveMeta(id, m);
  (liveBuf[id] = liveBuf[id] || []).push({ t: r.t, v: r.volt, sv: r.starterVolt, sp: r.starterPct });
  if (liveBuf[id].length > 400) liveBuf[id].splice(0, liveBuf[id].length - 400);
  { const d = dev(id); if (d) { const st = batteryState(d, m); if (st && !st.charging) { calibrateGain(d, m, st); if (st.conf === 'High') {
        const lo15 = Math.min(r.volt, ...(liveBuf[id] || []).filter(p => r.t - p.t <= 15 * 60000).map(p => p.v));
        if (r.volt - lo15 < 0.1) { { const lh = m.chgHist && m.chgHist[m.chgHist.length - 1]; if (lh && lh.rested == null && r.t - lh.end >= SETTLE_CHG && r.t - lh.end < 72 * HOUR) calibrateCharge(m, st.soc); } m.restSoc = { soc: st.soc, t: r.t }; m.chgDone = null; saveMeta(id, m); } } } } }
  try { checkAlerts(id, r, m); saveMeta(id, m); } catch {}
  if (trips[id] && !m.chg && Date.now() - lastAutoChk > 60000) { lastAutoChk = Date.now(); const tr = trips[id];
    if (m.crankFetchedAt && m.crankFetchedAt < tr.start + 5000 && Date.now() - tr.start > 30000 && Date.now() - tr.start < 15 * 60000) fetchCranks(id); else try { autoChargerCheck(id); } catch {} }
  if (id === current) { updateGlance(); renderForce(); }
  if (id === current || tab === 'devices') render();
}
function onPacket(id, raw) {
  const c = conns.get(id); if (!c || raw.length < 16) return;
  const p = decodePacket(raw);
  if (c.crank) {
    if (p[0] === 0xd1 && p[1] === 0x55 && p[2] === 0x07) { const r = parseRealtime(p); if (r) onReading(id, r); return; }
    if (p[0] === 0xd1 && p[1] === 0x55 && p[2] === 0x09) return;                       // clock-set acknowledgement
    if (p[0] === 0xd1 && p[1] === 0x55 && p[2] === 0x0a && p.length === 16) {
      if (p[3] === 0xff) return finishCranks(id);                                        // d1 55 0a ff fe fe = done
      if (p[3] === 0x00) { if (!((p[4] << 8) | p[5])) finishCranks(id); return; }        // header: number of starts (0 = none new)
    }
    c.crank.buf.push(p); c.crank.last = Date.now(); return;
  }
  if (c.histWant != null) {
    if (p[0] === 0xd1 && p[1] === 0x55 && p[2] === 0x05) { c.histWant = ((p[4] << 8) | p[5]) * 4; c.histBuf = []; c.histLen = 0; c.histT0 = Date.now(); return; }
    if (p[0] === 0xd1 && p[1] === 0x55 && p[2] === 0x07) { const r = parseRealtime(p); if (r) onReading(id, r); return; }
    c.histBuf.push(p); c.histLen += p.length; c.histLast = Date.now();
    status[id] = `Syncing history… ${Math.min(100, Math.round(c.histLen / (c.histWant || 1) * 100))}%`;
    if (id === current) $('vehSub').textContent = status[id];
    if (c.histWant && c.histLen >= c.histWant) finishHistory(id);
    return;
  }
  if (p[0] === 0xd1 && p[1] === 0x55 && p[2] === 0x0f) { if (c.forceAck) { c.forceAck(); c.forceAck = null; } return; }
  const r = parseRealtime(p); if (r) onReading(id, r);
}
// Fill in what happened while the app was away: running voltage in the starter's 2-minute log, or a recorded start,
// moves "last charging" up so a battery that just drove home isn't called rested.
function resolveGap(id) {
  const m = meta(id), g = m.gap; if (!g || g.done) return;
  const h = loadHist(id); if (!h || h.synced < g.to) return;
  let lc = m.lastCharging || 0;
  for (let i = 0; i < h.v.length; i++) { const t = h.t0 - i * MIN2; if (t < g.from - 10 * 60000) break; if (h.v[i] >= CHARGING_V) { lc = Math.max(lc, t); break; } }   // log is newest-first
  (m.cranks || []).forEach(r => { if (r.t >= g.from - 60000 && r.t <= g.to && !(r.crankV != null && r.crankV >= 13.0) && crankDip(r) < 12.3) lc = Math.max(lc, r.t + 60000); });
  if (lc > (m.lastCharging || 0)) m.lastCharging = Math.min(lc, g.to);
  g.done = true; saveMeta(id, m);
}
function finishHistory(id) {
  const c = conns.get(id); if (!c || c.histWant == null) return;
  const all = new Uint8Array(c.histLen); let o = 0; c.histBuf.forEach(b => { all.set(b, o); o += b.length; });
  const recs = parseHistory(all.slice(0, c.histWant || all.length));
  c.histWant = null; c.histBuf = null; delete status[id];
  if (recs.length > 30) {
    const h = { t0: Math.floor(c.histT0 / MIN2) * MIN2, synced: Date.now(), v: recs.map(r => r.v) };
    if (!saveHist(id, h)) { h.v = h.v.slice(0, 6000); saveHist(id, h); }
    if (c.histManual) toast(`History synced — ${(recs.length * 2 / 60 / 24).toFixed(1)} days`);
    try { resolveGap(id); } catch (e) { console.error(e); }
    try { checkReportAlert(id); } catch {}
  }
  c.histManual = false;
  startPolling(id); render();
}
function startPolling(id) {
  const c = conns.get(id); if (!c) return; clearInterval(c.timer);
  const ask = () => BleClient.write(id, SVC, WR, toDV(REQ_REALTIME)).catch(() => {});
  c.timer = setInterval(ask, 5000); ask();
}
/* ---------- recorded engine starts (Ancel's "Last Cranking Data") ---------- */
async function fetchCranks(id) {
  const c = conns.get(id); if (!c) return;
  if (c.histWant != null || c.crank) { setTimeout(() => fetchCranks(id), 6000); return; }
  const m = meta(id), now = Math.floor(Date.now() / 1000);
  if ((m.cranks || []).some(r => r.crankV == null)) m.crankSince = null;   // older records lack cranking voltage: reload them once
  const from = m.crankSince ? Math.floor(m.crankSince / 1000) : now - 30 * 86400;
  clearInterval(c.timer);
  c.crank = { buf: [], last: Date.now() };
  try {
    await BleClient.write(id, SVC, WR, toDV(reqTime(now)));
    await new Promise(r => setTimeout(r, 300));
    await BleClient.write(id, SVC, WR, toDV(reqCranks(from, now)));
  } catch { c.crank = null; startPolling(id); return; }
  const watch = setInterval(() => { const cc = conns.get(id); if (!cc || !cc.crank) return clearInterval(watch);
    if (Date.now() - cc.crank.last > 4000) { clearInterval(watch); finishCranks(id); } }, 1000);
}
// A charger can jump straight to 14+ V, which looks like the alternator. The BS300 settles it: every real engine
// start is recorded as a dip with hundreds of amps; clamping a charger on is recorded with the voltage going UP
// (13 V+), or nothing at all. So a "drive" with no real start behind it, and none of Nissan's smart-charging
// jumps, is a charger. A manual "it's the engine" always wins.
// Did the engine crank since the battery was last seen resting? If we were watching just before (a reading under
// 13 V within 5 min) only starts after that count; if we connected mid-run, any start since the last drive (12 h max).
function crankedSinceRest(id, m, startT) {
  const low = (liveBuf[id] || []).filter(p => p.t < startT && p.v < RUN_V).pop();
  const since = low && startT - low.t <= 5 * 60000 ? low.t - 2 * 60000
    : Math.max(Date.now() - 12 * HOUR, m.lastTrip ? m.lastTrip.end + 60000 : 0);
  return (m.cranks || []).some(r => r.t >= since && !(r.crankV != null && r.crankV >= 13.0) && crankDip(r) < 12.3);
}
function autoChargerCheck(id) {
  const m = meta(id), tr = trips[id];
  if (!tr || m.chg || m.chgVeto || Date.now() - tr.start > 15 * 60000) return;
  if (!m.crankFetchedAt || m.crankFetchedAt < tr.start + 5000) return;                 // haven't read the start records since it began
  // look for a real start since the battery was last seen resting (or, if we connected mid-charge, since the last drive)
  if (crankedSinceRest(id, m, tr.start)) return;   // a real engine start
  // a charger holds its voltage: need a full minute of readings at 13 V+ (a few odd readings on connect aren't a charger)
  const w = (liveBuf[id] || []).filter(p => p.t >= Date.now() - 60000);
  if (Date.now() - tr.start < 60000 || w.length < 4 || w.some(p => p.v < RUN_V) || !(m.last && m.last.volt >= RUN_V)) return;
  // no start: a charger, even one that pulses up and down (that looks like Nissan's smart charging, but the engine never cranked)
  startCharger(id, m, Date.now(), { start: tr.start, startSoc: tr.startSoc });
  if (m.chg) m.chg.auto = true;
  delete trips[id]; m.lastCharging = 0; saveMeta(id, m);
  if (id === current) { toast('Charger detected: no engine start was recorded'); render(); }
  updateWake();
}
function finishCranks(id) {
  const c = conns.get(id); if (!c || !c.crank) return;
  const parts = c.crank.buf; c.crank = null;
  const all = new Uint8Array(parts.reduce((a, b) => a + b.length, 0)); let o = 0; parts.forEach(b => { all.set(b, o); o += b.length; });
  const recs = parseCranks(all), m = meta(id);
  if (recs.length) {
    const have = new Map((m.cranks || []).map(r => [r.t, r]));
    const known = new Set(have.keys());
    recs.forEach(r => have.set(r.t, r));
    m.cranks = [...have.values()].sort((a, b) => a.t - b.t).slice(-20);
    { const d = dev(id), fresh = recs.filter(r => !known.has(r.t) && Date.now() - r.t < 2 * HOUR && !isHookup(m, r) && crankDip(r) < weakV(dev(id)));
      if (fresh.length && m.crankSince) sendAlert('weak', id, m, 'Weak start' + (d ? ' · ' + d.name : ''), `The battery held only ${crankDip(fresh[fresh.length - 1]).toFixed(2)} V while starting. Check the battery soon.`, 0); }
    m.crankSince = m.cranks[m.cranks.length - 1].t + 1000;
  } else if (!m.crankSince) m.crankSince = Date.now() - 30 * DAY;
  m.crankFetchedAt = Date.now();
  saveMeta(id, m); startPolling(id);
  if (recs.length && id === current) { toast(recs.length === 1 ? 'New engine start recorded' : recs.length + ' engine starts loaded'); render(); }
  try { autoChargerCheck(id); } catch (e) { console.error(e); }
}

async function syncHistory(id) {
  const c = conns.get(id); if (!c) { toast('Connect to the starter first'); return; }
  if (c.histWant != null) return;
  if (c.crank) { setTimeout(() => syncHistory(id), 6000); return; }
  clearInterval(c.timer);
  Object.assign(c, { histWant: 0, histBuf: [], histLen: 0, histT0: Date.now(), histLast: Date.now() });
  status[id] = 'Syncing history…'; render();
  try { await BleClient.write(id, SVC, WR, toDV(REQ_HISTORY)); } catch { c.histWant = null; delete status[id]; startPolling(id); return; }
  const watch = setInterval(() => { const cc = conns.get(id); if (!cc || cc.histWant == null) return clearInterval(watch); if (Date.now() - cc.histLast > 5000) { clearInterval(watch); finishHistory(id); } }, 1000);
}
let connecting = false;
async function connectDev(id, quiet) {
  if (conns.has(id) || connecting) return false;
  if (!(await ensureBle())) return false;
  connecting = true; status[id] = 'Connecting…'; if (id === current) render();
  let ok = false;
  for (let attempt = 1; attempt <= 2 && !ok; attempt++) {
    try {
      await BleClient.connect(id, () => {
        const c = conns.get(id); if (c) { clearInterval(c.timer); conns.delete(id); }
        delete status[id]; updateWake(); render();
        setTimeout(autoConnect, 1500);              // dropped: start reconnecting right away
      }, { timeout: 7000 });
      await BleClient.startNotifications(id, SVC, NT, dv => onPacket(id, new Uint8Array(dv.buffer, dv.byteOffset, dv.byteLength)));
      conns.set(id, { timer: null, histWant: null, since: Date.now() }); ok = true;
      startPolling(id);
      setTimeout(() => fetchCranks(id), 2500);
      const h = loadHist(id), mg = meta(id).gap; if (!h || Date.now() - (h.synced || 0) > 20 * 60000 || (mg && !mg.done)) setTimeout(() => syncHistory(id), 9000);
    } catch (e) {
      try { await BleClient.disconnect(id); } catch {}
      if (attempt === 1) { status[id] = 'Connecting… try 2'; if (id === current) render(); await new Promise(r => setTimeout(r, 600)); }
    }
  }
  delete status[id]; connecting = false;
  if (!ok && !quiet) toast("Couldn't reach the starter — get closer and close the Ancel app.", 4500);
  render(); return ok;
}
async function disconnectDev(id) {
  const c = conns.get(id); if (c) clearInterval(c.timer); conns.delete(id);
  try { await BleClient.disconnect(id); } catch {}
}
// Keep trying saved vehicles while the app is open. A quick scan first finds which starters are actually
// in range (Android connects far more reliably to a device it has just seen), so we never sit through
// timeouts for vehicles that aren't nearby, and the current vehicle goes first.
let autoBusy = false, autoRuns = 0, directFail = 0;   // directFail: a direct try missed (truck away); scan for 30 s instead
async function autoConnect() {
  if (document.visibilityState !== 'visible' || !devices.length || autoBusy || connecting || scanning) return;
  const want = devices.map(d => d.id).filter(id => !conns.has(id));
  if (!want.length) return;
  if (!(await ensureBle())) return;
  autoBusy = true; autoRuns++;
  const seen = new Set();
  // like Ancel: go straight to the vehicle you're looking at (Android remembers it), no scan first
  if (current && want.includes(current) && meta(current).last && Date.now() - directFail > 30000) {
    directFail = Date.now();
    try { if (await connectDev(current, true)) { directFail = 0; autoBusy = false; if (want.length > 1) setTimeout(autoConnect, 1500); return; } } catch {}
  }
  try {
    try {
      await BleClient.requestLEScan({ allowDuplicates: false }, res => { const id = res.device && res.device.deviceId; if (want.includes(id)) seen.add(id); });
      await new Promise(done => { const t0 = Date.now(), iv = setInterval(() => {
        if ((current && seen.has(current)) || seen.size === want.length || Date.now() - t0 > 6000) { clearInterval(iv); done(); } }, 250); });
    } catch {}
    try { await BleClient.stopLEScan(); } catch {}
    // a starter that's already connected to the phone (or blocked from scans) may not show up: try it directly now and then
    if (current && want.includes(current) && !seen.has(current) && autoRuns % 3 === 1) seen.add(current);
    const order = [current, ...want].filter((v, i, a) => v && a.indexOf(v) === i && seen.has(v));
    for (const id of order) if (!conns.has(id)) await connectDev(id, true);
  } finally { autoBusy = false; }
}
// watchdog: "connected" but no readings for 30 s means the link went stale — drop it and reconnect
setInterval(() => {
  for (const [id, c] of conns) {
    const last = Math.max(c.since || 0, (meta(id).last || {}).t || 0);
    if (c.histWant == null && Date.now() - last > 30000) { disconnectDev(id).then(() => { render(); autoConnect(); }); }
  }
}, 10000);

/* ---------- add a vehicle (scan) ---------- */
let scanning = false, scanTimer = null;
async function openScan() {
  if (!(await ensureBle())) return;
  $('scanSheet').classList.remove('hide'); $('scanList').innerHTML = '<div class="small">Searching for Ancel starters…</div>';
  const found = new Map();
  const draw = () => {
    const items = [...found.values()].sort((a, b) => b.rssi - a.rssi);
    $('scanList').innerHTML = items.length ? items.map(f => {
      const k = KNOWN[f.id], have = dev(f.id);
      return `<div class="scanItem" data-id="${f.id}"><span><b>${esc(have ? have.name : k ? k[0] : 'Ancel starter')}</b><span class="sig">Serial ${serial(f.id)}${have ? ' · already added' : ''}</span></span><span class="sig">${f.rssi > -70 ? 'Strong' : f.rssi > -85 ? 'Medium' : 'Weak'} (${f.rssi})</span></div>`;
    }).join('') : '<div class="small">Searching for Ancel starters…</div>';
    document.querySelectorAll('.scanItem').forEach(el => el.onclick = () => pickScanned(el.dataset.id));
  };
  try {
    scanning = true;
    await BleClient.requestLEScan({ allowDuplicates: false }, res => {
      const name = res.localName || (res.device && res.device.name) || '';
      const uu = (res.uuids || []).map(u => u.toLowerCase());
      if (name !== 'Engine Booster' && !/^BS\d/i.test(name) && !uu.includes(SVC)) return;
      found.set(res.device.deviceId, { id: res.device.deviceId, rssi: res.rssi }); draw();
    });
    clearTimeout(scanTimer); scanTimer = setTimeout(stopScan, 25000);
  } catch (e) { $('scanList').innerHTML = `<div class="small">Couldn't scan: ${esc(e.message || e)}</div>`; }
}
async function stopScan() { clearTimeout(scanTimer); if (scanning) { scanning = false; try { await BleClient.stopLEScan(); } catch {} } }
async function pickScanned(id) {
  await stopScan(); $('scanSheet').classList.add('hide');
  if (!dev(id)) { const k = KNOWN[id]; devices.push({ id, name: k ? k[0] : 'My vehicle', model: k ? k[1] : 'Ancel', type: 'flooded' }); store.set('bw_devices', devices); }
  select(id); tab = 'battery'; render();
  await connectDev(id);
  if (!KNOWN[id]) { openEdit(id); toast('Name your vehicle and set its battery type'); }
}
$('addBtn').onclick = openScan;
$('scanClose').onclick = () => { stopScan(); $('scanSheet').classList.add('hide'); };

/* ---------- vehicle picker (tap the name at the top) ---------- */
$('vehicleBtn').onclick = () => {
  if (!devices.length) { tab = 'devices'; render(); return; }
  $('pickList').innerHTML = devices.map(d => `<div class="scanItem" data-id="${d.id}"><span><b>${esc(d.name)}</b><span class="sig">${esc(d.model || '')} · ${conns.has(d.id) ? 'live' : 'not connected'}</span></span><span>›</span></div>`).join('');
  document.querySelectorAll('#pickList .scanItem').forEach(el => el.onclick = () => { select(el.dataset.id); $('pickSheet').classList.add('hide'); connectDev(el.dataset.id, true); render(); });
  $('pickSheet').classList.remove('hide');
};
$('pickClose').onclick = () => $('pickSheet').classList.add('hide');

/* ---------- tabs, chart controls, full screen ---------- */
document.querySelectorAll('.tabs button').forEach(b => b.onclick = () => { tab = b.dataset.t; render(); });
const bindSeg = (sel, fn) => document.querySelectorAll(sel + ' button').forEach(b => b.onclick = () => { fn(b); render(); if (!$('fsView').classList.contains('hide')) drawFs(); });
bindSeg('#metricSeg', b => metric = b.dataset.m); bindSeg('#rangeSeg', b => range = +b.dataset.r);
bindSeg('#fsMetric', b => metric = b.dataset.m); bindSeg('#fsRange', b => range = +b.dataset.r);
$('syncBtn').onclick = () => { const c = current && conns.get(current); if (c) c.histManual = true; current && syncHistory(current); };
// keep the starter's own 2-minute log flowing in while connected, so the charts show every minute of a charge or drive
// even when the app was in the background: every 30 min, or every 15 min while a charger is on
setInterval(() => {
  for (const [id, c] of conns) {
    const h = loadHist(id), m = meta(id), every = m.chg ? 15 * 60000 : 30 * 60000;
    if (!c.crank && c.histWant == null && Date.now() - (c.histTry || 0) > 10 * 60000 && (!h || Date.now() - (h.synced || 0) > every)) { c.histTry = Date.now(); syncHistory(id); }
  }
}, 60000);

function drawFs() {
  const d = dev(current); if (!d) return;
  document.querySelectorAll('#fsMetric button').forEach(b => b.classList.toggle('on', b.dataset.m === metric));
  document.querySelectorAll('#fsRange button').forEach(b => b.classList.toggle('on', +b.dataset.r === range));
  $('fsTitle').textContent = d.name + ' · ' + (metric === 'soc' ? 'State of charge' : 'Voltage');
  const c = $('fsChart'), hAvail = Math.max(160, window.innerHeight - c.getBoundingClientRect().top - 14);
  drawMain(c, d, hAvail);
}
async function openFs() {
  $('fsView').classList.remove('hide');
  try { await ScreenOrientation.lock({ orientation: 'landscape' }); } catch {}
  setTimeout(drawFs, 350);
}
async function closeFs() {
  $('fsView').classList.add('hide');
  try { await ScreenOrientation.unlock(); } catch {}
  setTimeout(render, 300);
}
$('fsBtn').onclick = openFs; $('fsBack').onclick = closeFs;
window.addEventListener('resize', () => { if (!$('fsView').classList.contains('hide')) drawFs(); else render(); });

/* ---------- drive mode: trips + keep screen on ---------- */
const trips = {};
// Charge put back while driving, in % of a typical truck battery per minute in each mode. The starter can't
// measure current, so this is an estimate; it corrects itself (gainK) each time the battery rests afterwards.
const GAIN_RATE = { boost: 0.30, charging: 0.12, saving: 0, resting: -0.08 };
const runMode = v => v >= BOOST_V ? 'boost' : v >= CHARGING_V ? 'charging' : v >= RUN_V ? 'saving' : 'resting';
function restedSoc(d) {   // newest trustworthy level: this morning's 5 AM reading or a later fully rested live reading
  const rests = morningRest(histSeries(loadHist(d.id))), lr = rests[rests.length - 1], rs = meta(d.id).restSoc;
  if (rs && (!lr || rs.t > lr.t)) return rs.soc;
  return lr ? socFromVolt(lr.v, d.type) : null;
}
function trackTrip(id, r, m) {
  let tr = trips[id];
  if (isRunning(m)) {
    if (!tr) { const d = dev(id); tr = trips[id] = { start: r.t, lastT: r.t, saving: 0, charging: 0, boost: 0, min: r.volt, max: r.volt, offSince: 0,
      startSoc: d ? restedSoc(d) : null, gain: 0, pendGain: 0, lowSince: 0, glanceOff: false };
      setTimeout(() => fetchCranks(id), 20000); }
    const dt = Math.min(15000, r.t - tr.lastT);
    { // estimated charge gained; charging slows down as the battery fills
      const mode = runMode(r.volt), soc = (tr.startSoc ?? 70) + tr.gain, k = m.gainK || 1;
      let g = GAIN_RATE[mode] * dt / 60000 * k;
      if (g > 0) g *= Math.min(1, Math.max(0.15, (100 - soc) / 40));
      if (mode === 'resting') tr.pendGain += g; else { tr.gain += tr.pendGain + g; tr.pendGain = 0; }
      if (tr.startSoc != null) tr.gain = Math.min(tr.gain, 100 - tr.startSoc);
      tr.lowSince = r.volt < 12.0 ? (tr.lowSince || r.t) : 0;
    }
    if (r.volt >= BOOST_V) tr.boost += dt; else if (r.volt >= CHARGING_V) tr.charging += dt; else if (r.volt >= RUN_V) tr.saving += dt; else tr.pend = (tr.pend || 0) + dt;
    if (r.volt >= RUN_V && tr.pend) { tr.saving += tr.pend; tr.pend = 0; }
    tr.min = Math.min(tr.min, r.volt); tr.max = Math.max(tr.max, r.volt); tr.lastT = r.t; tr.offSince = 0;
  } else if (tr) {
    {                                  // no charging voltage for 5 min: parked, trip over
      tr.end = m.lastCharging || tr.lastT; tr.dur = tr.end - tr.start;
      if (tr.dur > 3 * 60000) m.lastTrip = { start: tr.start, end: tr.end, dur: tr.dur, saving: tr.saving, charging: tr.charging, boost: tr.boost, min: tr.min, max: tr.max,
        startSoc: tr.startSoc, gain: tr.gain, k: m.gainK || 1, cal: false };
      if (tr.dur > 3 * 60000) { const tot = (tr.saving || 0) + (tr.charging || 0) + (tr.boost || 0); if (tot > 0) { m.tripLog = (m.tripLog || []).concat({ t: tr.end, dur: tr.dur, saveFrac: (tr.saving || 0) / tot }).slice(-40); } }
      delete trips[id]; m.chgVeto = false;
    }
  }
  updateWake();
}
// After a drive, the first properly rested reading shows how much the drive really added: nudge the estimate toward it.
function calibrateGain(d, m, st) {
  const t = m.lastTrip;
  if (!t || t.cal || t.startSoc == null || !st || st.conf !== 'High' || !(t.gain >= 3)) return;
  const ratio = Math.min(2.5, Math.max(0.3, (st.soc - t.startSoc) / t.gain)), k = t.k || 1;
  m.gainK = Math.min(3, Math.max(0.3, 0.7 * k + 0.3 * k * ratio)); t.cal = true; saveMeta(d.id, m);
}

/* ---------- Force Start ---------- */
// Same two commands Ancel's app sends: "get ready" when the screen opens, then Force Start on a deliberate hold.
const FORCE_WINDOW = 10;           // seconds to crank after Force Start (Ancel shows the same countdown)
let forceOpen = false, forceTimer = null, holdTimer = null, holdT0 = 0, prepTimer = null, prepAsked = 0;
// "Get ready" tells the starter to top its pack up to 100%. One missed or ignored request left the pack sitting
// at 97%, so ask up to 3 times right away, then again every 15 s while the page is open and it isn't topping up.
async function sendPrep(id) {
  for (let i = 0; i < 3 && forceOpen; i++) {
    try { await sendForce(id, REQ_FORCE_PREP); prepAsked = Date.now(); return true; } catch { await new Promise(r => setTimeout(r, 800)); }
  }
  return false;
}
async function sendForce(id, cmd) {
  const c = conns.get(id); if (!c) throw new Error('not connected');
  const ack = new Promise((res, rej) => { c.forceAck = res; setTimeout(() => rej(new Error('no answer')), 3000); });
  await BleClient.write(id, SVC, WR, toDV(cmd));
  await ack;
}
function forceView(which) { ['fsReady', 'fsGo', 'fsDone'].forEach(k => $(k).classList.toggle('hide', k !== which)); }
async function openForce() {
  const d = dev(current);
  if (!d || !conns.has(d.id)) { toast('Connect to the starter first'); return; }
  forceOpen = true; forceView('fsReady'); $('force').classList.remove('hide'); renderForce();
  await sendPrep(d.id);   // still usable if it never answers: Force Start works without the top-up
  clearInterval(prepTimer);
  prepTimer = setInterval(() => {
    const r = meta(d.id).last;
    if (!forceOpen || !conns.has(d.id) || $('fsReady').classList.contains('hide') || !r || r.starterPct == null) return;
    if (r.starterPct < 100 && r.starterMode !== 2) sendPrep(d.id);
  }, 15000);
}
function closeForce() {
  forceOpen = false; clearInterval(forceTimer); forceTimer = null; clearInterval(prepTimer); prepTimer = null; cancelHold();
  $('force').classList.add('hide'); render();
}
function renderForce() {
  if (!forceOpen) return;
  const d = dev(current), r = d && meta(d.id).last;
  if (!r || r.starterPct == null) return;
  $('fPct').textContent = r.starterPct; $('fPack').style.height = r.starterPct + '%'; $('fPack').style.background = starterCol(r.starterPct);
  const ch = r.starterMode === 2;
  $('fFlow').classList.toggle('on', ch);
  $('fState').textContent = ch ? '⚡ Topping up' + (r.fullIn ? ' · full in ' + fmtEta(r.fullIn * 1000) : '') : r.starterPct >= 100 ? '● Full — ready' : '● Ready · asking it to top up';
  $('fState').style.color = ch ? 'var(--good)' : 'var(--muted)';
}
function cancelHold() { clearInterval(holdTimer); holdTimer = null; $('fHoldFill').style.width = '0'; $('fHoldTxt').textContent = 'Hold to Force Start'; }
function startHold(e) {
  e.preventDefault(); if (holdTimer) return;
  holdT0 = Date.now();
  holdTimer = setInterval(() => {
    const f = Math.min(1, (Date.now() - holdT0) / 1500);
    $('fHoldFill').style.width = (f * 100) + '%'; $('fHoldTxt').textContent = f < 1 ? 'Keep holding…' : 'Sending…';
    if (f >= 1) { clearInterval(holdTimer); holdTimer = null; goForce(); }
  }, 30);
}
async function goForce() {
  const d = dev(current);
  try { await sendForce(d.id, REQ_FORCE_GO); }
  catch { cancelHold(); toast("The starter didn't answer — stay close and try again", 4500); return; }
  cancelHold(); forceView('fsGo');
  let left = FORCE_WINDOW; $('fCount').textContent = left + 's';
  try { navigator.vibrate && navigator.vibrate([200, 100, 200]); } catch {}
  clearInterval(forceTimer);
  forceTimer = setInterval(() => {
    left--; $('fCount').textContent = Math.max(0, left) + 's';
    if (left <= 0) { clearInterval(forceTimer); forceTimer = null; forceView('fsDone'); }
  }, 1000);
}
$('forceBtn').onclick = openForce;
$('fClose').onclick = closeForce;
$('fDone').onclick = closeForce;
$('fAgain').onclick = () => { forceView('fsReady'); renderForce(); };
['pointerdown'].forEach(ev => $('fHold').addEventListener(ev, startHold));
['pointerup', 'pointerleave', 'pointercancel'].forEach(ev => $('fHold').addEventListener(ev, () => { if (holdTimer) cancelHold(); }));

/* ---------- glance drive screen ---------- */
const GLANCE = { boost: ['FAST CHARGE', 'var(--good)', 'Braking or coasting — alternator charging the truck battery hard'], charging: ['CHARGING', 'var(--accent)', 'Charging normally'],
  saving: ['FUEL-SAVING', 'var(--warn)', 'Alternator turned down to save gas'], resting: ['RESTING', 'var(--warn)', 'Alternator paused — battery running the truck. Normal.'] };
let glanceOpen = false;
function glanceWanted() {
  const d = dev(current); if (!d || !conns.has(d.id)) return false;
  const m = meta(d.id), tr = trips[d.id];
  if (glanceManual) return isRunning(m) || !!tr;
  return store.get('bw_glance_auto', true) && isRunning(m) && !!tr && !tr.glanceOff && $('fsView').classList.contains('hide') && !forceOpen;
}
let glanceManual = false, glanceNotSince = 0, glanceForceClose = false;
async function updateGlance() {
  const want = glanceWanted();
  // Follows however the phone sits in its holder (no forced landscape), and rides out short Bluetooth
  // drops: it only closes after 60 s of not driving, so it doesn't flicker open/closed.
  if (want) glanceNotSince = 0; else if (!glanceNotSince) glanceNotSince = Date.now();
  const closeNow = !want && (glanceForceClose || Date.now() - glanceNotSince > 60000);
  glanceForceClose = false;
  if (want && !glanceOpen) { glanceOpen = true; $('glance').classList.remove('hide'); }
  else if (closeNow && glanceOpen) { glanceOpen = false; glanceManual = false; $('glance').classList.add('hide'); setTimeout(render, 300); }
  if (glanceOpen) renderGlance();
}
function renderGlance() {
  const d = dev(current); if (!d) return;
  const m = meta(d.id), r = m.last, tr = trips[d.id]; if (!r) return;
  let [word, col, note] = GLANCE[runMode(r.volt)];
  if (r.volt > 15.2) [word, col, note] = ['CHECK', 'var(--bad)', 'Voltage very high — have the charging system checked'];
  else if (tr && tr.lowSince && r.t - tr.lowSince > 3 * 60000) [word, col, note] = ['CHECK', 'var(--bad)', `Not charging for ${Math.round((r.t - tr.lowSince) / 60000)} min — keep an eye on it`];
  $('gWord').textContent = word; $('gWord').style.color = col; $('gStripe').style.background = col;
  $('gVolt').textContent = r.volt.toFixed(1) + ' V'; $('gNote').textContent = note;
  $('gVeh').textContent = d.name + ' · live';
  if (tr) {
    const mins = Math.round((r.t - tr.start) / 60000), g = Math.round(tr.gain);
    $('gTrip').textContent = 'Trip ' + (mins >= 60 ? Math.floor(mins / 60) + ' h ' + (mins % 60) + ' min' : mins + ' min');
    $('gGain').textContent = (g >= 0 ? '+' : '') + g + '%';
    $('gNow').textContent = tr.startSoc != null ? `${tr.startSoc}% → ~${Math.round(tr.startSoc + tr.gain)}%` : 'estimate';
    const tot = (tr.saving + tr.charging + tr.boost + (tr.pend || 0)) || 1, pc = x => (x / tot * 100) + '%';
    $('gBar').innerHTML = `<div style="width:${pc(tr.boost)};background:var(--good)"></div><div style="width:${pc(tr.charging)};background:var(--accent)"></div><div style="width:${pc(tr.saving + (tr.pend || 0))};background:var(--warn)"></div>`;
  } else { $('gTrip').textContent = ''; $('gGain').textContent = '—'; $('gNow').textContent = ''; $('gBar').innerHTML = ''; }
}
$('gClose').onclick = () => { const tr = trips[current]; if (tr) tr.glanceOff = true; glanceManual = false; glanceForceClose = true; updateGlance(); };
$('glanceBtn').onclick = () => { if (!trips[current] && !isRunning(meta(current))) { toast('Opens once the engine is running'); return; } const tr = trips[current]; if (tr) tr.glanceOff = false; glanceManual = true; updateGlance(); };

function tripHtml(t, title) {
  const tot = (t.saving + t.charging + t.boost) || 1, pc = x => Math.round(x / tot * 100);
  const mins = Math.round((t.dur || (t.lastT - t.start)) / 60000), dtxt = mins >= 60 ? Math.floor(mins / 60) + ' h ' + (mins % 60) + ' min' : mins + ' min';
  return `<div class="small">${esc(title)} · ${dtxt}</div>
    <div style="display:flex;height:10px;border-radius:6px;overflow:hidden;margin:8px 0 6px;background:var(--card2)">
      <div style="width:${pc(t.saving)}%;background:var(--warn)"></div><div style="width:${pc(t.charging)}%;background:var(--accent)"></div><div style="width:${pc(t.boost)}%;background:var(--good)"></div></div>
    <div style="display:flex;justify-content:space-between;font-size:12px;color:var(--muted)"><span>Fuel-saving ${pc(t.saving)}%</span><span>Charging ${pc(t.charging)}%</span><span>Fast ${pc(t.boost)}%</span></div>
    <div class="small" style="margin-top:6px">Voltage ${t.min.toFixed(2)}–${t.max.toFixed(2)} V</div>`;
}
let wakeManual = store.get('bw_wake_manual', false), awake = false, parkedAt = 0, phoneCharging = false, lastTouch = Date.now(), guardOn = false;
const WAKE_NOTES = { off: 'Phone sleeps normally', drive: 'On while the engine runs', plug: 'While driving, or whenever the phone is plugged in', always: 'Whenever the app is open (uses more phone battery)' };
function wakeMode() { const m = store.get('bw_wake_mode', null); return m || (store.get('bw_wake_auto', true) ? 'plug' : 'off'); }
function engineRunning() { for (const [id] of conns) { const m = meta(id); if (isRunning(m)) return true; } return false; }
async function readPhoneCharging() { try { const i = await Device.getBatteryInfo(); if (typeof i.isCharging === 'boolean') phoneCharging = i.isCharging; } catch {} }
try { navigator.getBattery && navigator.getBattery().then(b => { phoneCharging = b.charging; b.addEventListener('chargingchange', () => { phoneCharging = b.charging; updateWake(); }); }).catch(() => {}); } catch {}
async function updateWake() {
  await readPhoneCharging();
  const running = engineRunning(), mode = wakeMode();
  if (running) parkedAt = 0; else if (!parkedAt) parkedAt = Date.now();
  const driving = running || (Object.keys(trips).length && Date.now() - parkedAt < 2 * 60000);
  const autoWant = mode === 'always' || (mode !== 'off' && driving) || (mode === 'plug' && phoneCharging);
  const want = wakeManual || autoWant;
  try { if (want && !awake) { await KeepAwake.keepAwake(); awake = true; } else if (!want && awake) { await KeepAwake.allowSleep(); awake = false; } } catch {}
  updateGuard(running);
  renderWake();
}
/* burn-in guard: after 10 min parked with the screen held on and no touch, dim it and nudge the layout a few pixels each minute */
function updateGuard(running) {
  const on = awake && !running && Date.now() - lastTouch > 10 * 60000;
  if (on !== guardOn) { guardOn = on; document.body.classList.toggle('guard', on); if (!on) $('app').style.transform = ''; }
}
setInterval(() => { if (guardOn) { const r = () => Math.round(Math.random() * 8 - 4); $('app').style.transform = `translate(${r()}px,${r()}px)`; } else updateGuard(engineRunning()); }, 60000);
['pointerdown', 'keydown'].forEach(ev => document.addEventListener(ev, () => { lastTouch = Date.now(); if (guardOn) updateGuard(true); }, true));
function renderWake() {
  const b = $('wakeBtn'); b.textContent = wakeManual ? '☀ Screen on — tap to allow sleep' : '☀ Keep screen on'; b.classList.toggle('on', wakeManual);
  const t = $('wakeTopBtn'); t.classList.toggle('on', wakeManual); t.title = wakeManual ? 'Screen held on. Tap to let it sleep' : 'Tap to keep the screen on';
  const mode = wakeMode(); if ($('wakeModeNote')) $('wakeModeNote').textContent = WAKE_NOTES[mode];
  $('wakeNote').textContent = wakeManual ? 'Screen stays on until you tap ☀ again.' : awake ? 'Screen is being kept on (' + WAKE_NOTES[mode].toLowerCase() + ').' : '';
}
const toggleWake = () => { wakeManual = !wakeManual; store.set('bw_wake_manual', wakeManual); toast(wakeManual ? 'Screen will stay on' : 'Screen can sleep again'); updateWake(); };
$('wakeBtn').onclick = toggleWake; $('wakeTopBtn').onclick = toggleWake;

/* ---------- updates (GitHub releases) ---------- */
const verNum = v => String(v).replace(/^v/, '').split('.').map(n => parseInt(n, 10) || 0);
const newer = (a, b) => { const x = verNum(a), y = verNum(b); for (let i = 0; i < 3; i++) { if ((x[i] || 0) !== (y[i] || 0)) return (x[i] || 0) > (y[i] || 0); } return false; };
async function checkUpdate(manual) {
  try {
    const rel = await fetch(`https://api.github.com/repos/${REPO}/releases/latest`).then(r => r.json());
    const asset = (rel.assets || []).find(a => a.name.endsWith('.apk'));
    if (rel.tag_name && asset && newer(rel.tag_name, APP_VERSION)) {
      const go = () => Browser.open({ url: asset.browser_download_url });
      $('updNote').innerHTML = `New version ${esc(rel.tag_name)} available. <a href="#" id="getUpd" style="color:var(--accent)">Download and install</a>`;
      $('getUpd').onclick = e => { e.preventDefault(); e.stopPropagation(); go(); };
      // banner on whatever screen is open: one tap to install, no digging through Settings
      const b = $('updBanner');
      b.innerHTML = `<button class="updX" aria-label="Later">✕</button><b>Update ${esc(rel.tag_name)} is ready</b><span>You have v${esc(APP_VERSION)}. Tap to download, then open it to install.</span><button class="updGoBtn">Install update</button>`;
      b.querySelector('.updGoBtn').onclick = go; b.querySelector('.updX').onclick = () => b.classList.add('hide');
      b.classList.remove('hide');
    } else if (manual) $('updNote').textContent = 'You have the latest version.';
    store.set('bw_upd_checked', Date.now());
  } catch { if (manual) $('updNote').textContent = "Couldn't check for updates — no connection?"; }
}
$('updBtn').onclick = () => checkUpdate(true);

/* ---------- Android back button + resume ---------- */
App.addListener('backButton', () => {
  if (forceOpen) return closeForce();
  if (glanceOpen) return $('gClose').onclick();
  if (!$('fsView').classList.contains('hide')) return closeFs();
  if (!$('scanSheet').classList.contains('hide')) { stopScan(); return $('scanSheet').classList.add('hide'); }
  if (!$('pickSheet').classList.contains('hide')) return $('pickSheet').classList.add('hide');
  if (!$('reportSheet').classList.contains('hide')) return $('reportSheet').classList.add('hide');
  if (tab !== 'battery') { tab = 'battery'; return render(); }
  App.minimizeApp();
});
App.addListener('resume', () => { autoConnect(); updateWake(); render(); });

/* ---------- start ---------- */
render();
// One-time cleanup: "charges" logged in the last 3 days that began within 8 h of a real engine start were the
// alternator (app reconnected mid-drive in fuel-saving mode), not a plug-in charger. Remove them, and count that
// time as running so the battery isn't called rested right after the drive.
try { devices.forEach(d => {
  const m = meta(d.id); if (m.fixFake1) return;
  const real = t => (m.cranks || []).some(r => r.t <= t && r.t >= t - 8 * HOUR && !(r.crankV != null && r.crankV >= 13.0) && crankDip(r) < 12.3);
  const fake = x => x && x.start > Date.now() - 3 * 24 * HOUR && real(x.start);
  let removed = false;
  if (m.chg && !m.chg.manual && fake(m.chg)) { m.lastCharging = Math.max(m.lastCharging || 0, m.chg.lastT || Date.now()); m.chg = null; removed = true; }
  const keep = (m.chgHist || []).filter(x => { if (fake(x)) { m.lastCharging = Math.max(m.lastCharging || 0, x.end); removed = true; return false; } return true; });
  if (removed) {
    m.chgHist = keep; m.chgLog = (m.chgLog || []).filter(x => !fake(x));
    if (m.chgDone && fake(m.chgDone)) delete m.chgDone;
    delete m.chgEnd; delete m.gainK;   // the drive's gain may have been "calibrated" against the false rested reading
  }
  m.fixFake1 = true; saveMeta(d.id, m);
}); } catch (e) { console.error(e); }
// One-time cleanup 2: a "charge" that never reached charger voltage (odd readings on connect) never happened.
try { devices.forEach(d => {
  const m = meta(d.id); if (m.fixFake2) return;
  const never = x => x && x.start > Date.now() - 3 * 24 * HOUR && (x.pts || []).length && Math.max(...x.pts.map(p => p.v || 0)) < RUN_V;
  let removed = false;
  if (m.chg && !m.chg.manual && never(m.chg)) { m.chg = null; removed = true; }
  const keep = (m.chgHist || []).filter(x => { if (never(x)) { removed = true; return false; } return true; });
  if (removed) {
    m.chgLog = (m.chgLog || []).filter(x => !(x.start > Date.now() - 3 * 24 * HOUR) || keep.some(k => k.start === x.start));
    m.chgHist = keep;
    if (m.chgDone && !keep.some(k => k.end === m.chgDone.end)) delete m.chgDone;
    if (m.chgEnd && m.chgEnd === m.lastCharging) {   // its "unplugged" time stood in for the last run: use the starter's log instead
      const h = loadHist(d.id); let lc = 0;
      if (h) for (let i = 0; i < h.v.length; i++) if (h.v[i] >= CHARGING_V) { lc = h.t0 - i * MIN2; break; }   // log is newest-first
      m.lastCharging = lc || (m.lastTrip ? m.lastTrip.end : 0); delete m.chgEnd;
    }
  }
  m.fixFake2 = true; saveMeta(d.id, m);
}); } catch (e) { console.error(e); }
try { render(); } catch {}
autoConnect();
setInterval(autoConnect, 4000);   // autoBusy keeps runs from overlapping
setInterval(() => { if (!conns.size) render(); updateWake(); updateGlance(); updateBg(); }, 30000);
setTimeout(() => { if (Object.keys(AL_DEF).some(alOn)) notifySetup(); updateBg(); }, 4000);
setTimeout(() => checkUpdate(false), 3000);                                  // every time the app opens
App.addListener('resume', () => { if (Date.now() - store.get('bw_upd_checked', 0) > HOUR) checkUpdate(false); });
window.__bwReady = true;                                                     // started fine: no rescue banner
