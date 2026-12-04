/* ---------- AES-128 (single block, no padding) ---------- */
export const AES = (() => {
  const S = new Uint8Array(256), Si = new Uint8Array(256);
  // build S-box
  let p = 1, q = 1;
  do {
    p = p ^ ((p << 1) & 0xff) ^ (p & 0x80 ? 0x1b : 0);
    q ^= q << 1; q ^= q << 2; q ^= q << 4; q &= 0xff; if (q & 0x80) q ^= 0x09;
    const x = q ^ ((q << 1 | q >> 7) & 0xff) ^ ((q << 2 | q >> 6) & 0xff) ^ ((q << 3 | q >> 5) & 0xff) ^ ((q << 4 | q >> 4) & 0xff);
    S[p] = (x ^ 0x63) & 0xff;
  } while (p !== 1);
  S[0] = 0x63;
  for (let i = 0; i < 256; i++) Si[S[i]] = i;
  const xt = b => ((b << 1) ^ (b & 0x80 ? 0x1b : 0)) & 0xff;
  const mul = (a, b) => { let r = 0; while (b) { if (b & 1) r ^= a; a = xt(a); b >>= 1; } return r; };
  function expand(key) {
    const w = new Uint8Array(176); w.set(key);
    let rcon = 1;
    for (let i = 16; i < 176; i += 4) {
      let t = w.slice(i - 4, i);
      if (i % 16 === 0) {
        t = [S[t[1]] ^ rcon, S[t[2]], S[t[3]], S[t[0]]];
        rcon = xt(rcon);
      }
      for (let j = 0; j < 4; j++) w[i + j] = w[i - 16 + j] ^ t[j];
    }
    return w;
  }
  function encrypt(key, input) {
    const w = expand(key), s = Uint8Array.from(input);
    const addRK = r => { for (let i = 0; i < 16; i++) s[i] ^= w[r * 16 + i]; };
    addRK(0);
    for (let r = 1; r <= 10; r++) {
      for (let i = 0; i < 16; i++) s[i] = S[s[i]];
      const t = Uint8Array.from(s);
      for (let c = 0; c < 4; c++) for (let row = 0; row < 4; row++) s[c * 4 + row] = t[((c + row) % 4) * 4 + row];
      if (r < 10) for (let c = 0; c < 4; c++) {
        const a = s.slice(c * 4, c * 4 + 4);
        s[c*4]   = mul(a[0],2)^mul(a[1],3)^a[2]^a[3];
        s[c*4+1] = a[0]^mul(a[1],2)^mul(a[2],3)^a[3];
        s[c*4+2] = a[0]^a[1]^mul(a[2],2)^mul(a[3],3);
        s[c*4+3] = mul(a[0],3)^a[1]^a[2]^mul(a[3],2);
      }
      addRK(r);
    }
    return s;
  }
  function decrypt(key, input) {
    const w = expand(key), s = Uint8Array.from(input);
    const addRK = r => { for (let i = 0; i < 16; i++) s[i] ^= w[r * 16 + i]; };
    addRK(10);
    for (let r = 9; r >= 0; r--) {
      const t = Uint8Array.from(s);
      for (let c = 0; c < 4; c++) for (let row = 0; row < 4; row++) s[((c + row) % 4) * 4 + row] = t[c * 4 + row];
      for (let i = 0; i < 16; i++) s[i] = Si[s[i]];
      addRK(r);
      if (r > 0) for (let c = 0; c < 4; c++) {
        const a = s.slice(c * 4, c * 4 + 4);
        s[c*4]   = mul(a[0],14)^mul(a[1],11)^mul(a[2],13)^mul(a[3],9);
        s[c*4+1] = mul(a[0],9)^mul(a[1],14)^mul(a[2],11)^mul(a[3],13);
        s[c*4+2] = mul(a[0],13)^mul(a[1],9)^mul(a[2],14)^mul(a[3],11);
        s[c*4+3] = mul(a[0],11)^mul(a[1],13)^mul(a[2],9)^mul(a[3],14);
      }
    }
    return s;
  }
  return { encrypt, decrypt };
})();

/* ---------- Ancel protocol (BM300 Pro / BS200 / BS300 family) ---------- */
export const KEY = new Uint8Array([108,101,97,103,101,110,100,255,254,48,49,48,48,48,48,64]);
export const SVC = '0000fff0-0000-1000-8000-00805f9b34fb';
export const WR  = '0000fff3-0000-1000-8000-00805f9b34fb';
export const NT  = '0000fff4-0000-1000-8000-00805f9b34fb';
const req = b3 => { const a = new Uint8Array(16); a[0] = 0xd1; a[1] = 0x55; a.set(b3, 2); return AES.encrypt(KEY, a); };
export const REQ_REALTIME = req([0x07]);
export const REQ_HISTORY  = req([0x05, 0, 0, 0, 1]);      // d15505 byte 6 = 01: full stored history
// Force Start, as sent by Ancel's own app (captured from its Bluetooth traffic):
//  0f 03 = "get ready": the starter tops its pack up to 100% (sent when Ancel's Forced Start page opens)
//  0f 01 = Force Start: the starter connects its pack to the car battery for a short window so the engine can crank
// The starter acknowledges both with d1 55 0f 01.
export const REQ_FORCE_PREP = req([0x0f, 0x03]);
export const REQ_FORCE_GO   = req([0x0f, 0x01]);

export function decodePacket(bytes) {
  const out = new Uint8Array(bytes.length - bytes.length % 16);
  for (let i = 0; i + 16 <= bytes.length; i += 16) out.set(AES.decrypt(KEY, bytes.slice(i, i + 16)), i);
  return out;
}
export function parseRealtime(p) {
  if (p[0] !== 0xd1 || p[1] !== 0x55 || p[2] !== 0x07 || p[3] === 0xff) return null;
  const u16 = i => (p[i] << 8) | p[i + 1];
  const r = { ancelPct: p[6], volt: u16(7) / 100, state: p[5] };   // state 2 = car battery being charged
  if (p.length >= 32) {
    r.tempC = u16(9);
    // byte 11 = starter mode (0 idle, 1 idle with engine running, 2 charging), byte 12 = starter %
    r.starterMode = p[11]; r.starterPct = p[12]; r.starterVolt = u16(13) / 100;
    r.fullIn = p[11] === 2 ? p[4] : null;          // seconds until the pack is full (Ancel's "Full of Time")
  }
  else r.tempC = (p[3] === 1 ? -1 : 1) * p[4];
  return r;
}
// 4-byte records, newest first, 2 minutes apart: 12-bit voltage (x0.01 V), 8-bit Ancel %, flags
export function parseHistory(bytes) {
  const out = [];
  for (let i = 0; i + 4 <= bytes.length; i += 4) {
    if (!bytes[i] && !bytes[i + 1] && !bytes[i + 2] && !bytes[i + 3]) continue;
    out.push({ v: ((bytes[i] << 4) | (bytes[i + 1] >> 4)) / 100, pct: ((bytes[i + 1] & 15) << 4) | (bytes[i + 2] >> 4) });
  }
  return out;
}
