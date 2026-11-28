export const CURVES = {
  flooded: [[12.73,100],[12.62,90],[12.50,80],[12.37,70],[12.24,60],[12.10,50],[11.96,40],[11.81,30],[11.66,20],[11.51,10],[11.31,0]],
  efb:     [[12.78,100],[12.66,90],[12.54,80],[12.41,70],[12.28,60],[12.14,50],[12.00,40],[11.85,30],[11.70,20],[11.55,10],[11.35,0]],
  agm:     [[12.85,100],[12.75,90],[12.62,80],[12.50,70],[12.37,60],[12.24,50],[12.10,40],[11.96,30],[11.81,20],[11.66,10],[11.51,0]],
};
export function socFromVolt(v, type) {
  const c = CURVES[type] || CURVES.flooded;
  if (v >= c[0][0]) return 100;
  if (v <= c[c.length - 1][0]) return 0;
  for (let i = 0; i < c.length - 1; i++) {
    const [v1, s1] = c[i], [v2, s2] = c[i + 1];
    if (v <= v1 && v >= v2) return Math.round(s2 + (v - v2) / (v1 - v2) * (s1 - s2));
  }
  return 0;
}
export const CHARGING_V = 13.3, BOOST_V = 14.0, SURFACE_V = 12.95, RUN_V = 13.0;
export const MIN2 = 120000, HOUR = 3600000, DAY = 86400000;
export const fmtF = c => Math.round(c * 9 / 5 + 32) + '\u00b0F';
/* ---------- History analysis ---------- */
export function histSeries(h) {      // oldest-first [{t,v}] from stored {t0, v[]}
  if (!h) return [];
  const n = h.v.length, out = new Array(n);
  for (let i = 0; i < n; i++) out[n - 1 - i] = { t: h.t0 - i * MIN2, v: h.v[i] };
  return out;
}
export function findStarts(s) {
  // a start = a dip well below the resting level followed by alternator voltage within ~6 min
  const out = [];
  for (let i = 1; i < s.length - 1; i++) {
    const prev = s[i - 1].v, cur = s[i].v;
    if (cur < 12.2 && prev < RUN_V && prev - cur > 0.25) {
      let running = false;   // engine caught: voltage jumps above any resting level within ~8 min
      for (let j = i + 1; j < Math.min(s.length, i + 5); j++) if (s[j].v >= 12.85) { running = true; break; }
      if (running) { out.push({ t: s[i].t, v: cur, rest: prev }); i += 5; }
    }
  }
  return out;
}
export function morningRest(s) {
  // per day: reading closest to 5 AM, only if no charging in the previous 3 hours
  const byDay = new Map();
  for (let i = 0; i < s.length; i++) {
    const d = new Date(s[i].t), hr = d.getHours() + d.getMinutes() / 60;
    if (hr < 4.5 || hr > 5.5) continue;
    let ok = true;
    for (let j = Math.max(0, i - 90); j < i; j++) if (s[j].v >= RUN_V) { ok = false; break; }
    if (!ok) continue;
    const key = d.toDateString(), diff = Math.abs(hr - 5);
    if (!byDay.has(key) || diff < byDay.get(key).diff) byDay.set(key, { t: s[i].t, v: s[i].v, diff });
  }
  return [...byDay.values()].sort((a, b) => a.t - b.t);
}
export function overnightDrain(s) {
  // latest night: 11 PM -> 5 AM with the engine off the whole time and no load spikes; volts lost per hour
  for (let i = s.length - 1; i >= 0; i--) {
    const d = new Date(s[i].t);
    if (d.getHours() !== 5 || d.getMinutes() > 2) continue;
    const startT = s[i].t - 6 * HOUR;
    const j = s.findIndex(p => p.t >= startT); if (j < 0 || j >= i) continue;
    let clean = s[j].t - startT < 10 * 60000;
    for (let k = Math.max(0, j - 90); k <= i && clean; k++) if (s[k].v >= RUN_V || (k > j && s[k - 1].v - s[k].v > 0.1)) clean = false;
    if (clean) return { rate: (s[j].v - s[i].v) / 6, hours: 6, from: s[j].t };
  }
  return null;
}
export function grade(d, s, m) {
  const reasons = []; let score = 100;
  const rests = morningRest(s), starts = findStarts(s), drain = overnightDrain(s);
  if (rests.length) {
    const recent = rests.slice(-3), avg = recent.reduce((a, r) => a + r.v, 0) / recent.length, soc = socFromVolt(avg, d.type);
    if (soc >= 80) reasons.push(['✅', `Rests at ${avg.toFixed(2)} V (~${soc}%) overnight`]);
    else if (soc >= 60) { score -= 15; reasons.push(['⚠️', `Rests at ${avg.toFixed(2)} V (~${soc}%) — not getting fully charged`]); }
    else { score -= 35; reasons.push(['❌', `Rests at ${avg.toFixed(2)} V (~${soc}%) — low; charge it and re-check`]); }
    if (rests.length >= 5) {
      const first = rests.slice(0, 2).reduce((a, r) => a + r.v, 0) / 2, last = recent.reduce((a, r) => a + r.v, 0) / recent.length;
      if (first - last > 0.15) { score -= 15; reasons.push(['⚠️', `Morning voltage down ${(first - last).toFixed(2)} V over ${rests.length} days`]); }
    }
  }
  if (drain) {
    const mv = drain.rate * 1000;
    if (mv < 0) { /* voltage rose while parked (e.g. charger) — skip */ }
    else if (mv < 12) reasons.push(['✅', `Parked drain ${mv.toFixed(0)} mV/hour — normal`]);
    else if (mv < 25) { score -= 10; reasons.push(['⚠️', `Parked drain ${mv.toFixed(0)} mV/hour — a little high`]); }
    else { score -= 25; reasons.push(['❌', `Parked drain ${mv.toFixed(0)} mV/hour — something may be draining it`]); }
  }
  if (starts.length) {
    const recent = starts.slice(-5), low = Math.min(...recent.map(x => x.v));
    if (low >= 10.5) reasons.push(['✅', `Recent starts hold ${low.toFixed(2)} V or better`]);
    else if (low >= 9.6) { score -= 15; reasons.push(['⚠️', `A recent start dipped to ${low.toFixed(2)} V`]); }
    else { score -= 30; reasons.push(['❌', `A recent start dipped to ${low.toFixed(2)} V — weak`]); }
  }
  if (d.installed) {
    const yrs = (Date.now() - new Date(d.installed + '-01').getTime()) / (365.25 * DAY);
    if (yrs >= 3) { score -= 10; reasons.push(['⚠️', `${yrs.toFixed(1)} years old — Arizona heat usually ends batteries at 2–4 years`]); }
  }
  if (m.maxTemp != null && m.maxTemp >= 60) { score -= 5; reasons.push(['⚠️', `Under-hood heat reached ${fmtF(m.maxTemp)}`]); }
  if (!reasons.length) return null;
  const g = score >= 90 ? 'A' : score >= 80 ? 'B' : score >= 65 ? 'C' : score >= 50 ? 'D' : 'F';
  const col = { A: 'var(--good)', B: 'var(--good)', C: 'var(--warn)', D: 'var(--bad)', F: 'var(--bad)' }[g];
  const sum = { A: 'Healthy battery.', B: 'Good — keep an eye on it.', C: 'Fair — worth a load test soon.', D: 'Weak — test or replace.', F: 'Failing — replace soon.' }[g];
  return { g, col, sum, reasons };
}

