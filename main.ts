// Tiny spreadsheet evaluator for the make.fun tiny-spreadsheet bounty: the kit SPEC's formula subset with its
// exact semantics (refs/ranges, IF, SUM, AVERAGE, MIN, MAX, COUNT, VLOOKUP, INDEX, MATCH, CONCAT, LEFT, RIGHT,
// LEN, DATE, YEAR, MONTH, DAY, Excel coercions, error values, #CIRC! on reference cycles). Node 22, no deps.
import { mkdirSync as Mk, readdirSync as Rd, readFileSync as Rf, writeFileSync as Wf } from 'node:fs';
import { join } from 'node:path';
// A value: number | string | boolean | null (blank) | {e} (error).
const E = (c) => ({ e: c }), XE = (v) => v !== null && typeof v == 'object' && typeof v.e == 'string';
const DV = '#DIV/0!', VL = '#VALUE!', RF = '#REF!', NM = '#NAME?', NA = '#N/A', NU = '#NUM!', CI = '#CIRC!';
const CO = (s) => ({ c: s.charCodeAt(0) - 64, r: +s.slice(1) });
function tk(s) {
  const o = []; let i = 0, m;
  while (i < s.length) {
    let r = s.slice(i); if (/^\s*$/.test(r)) break;
    const p = /^\s*/.exec(r)[0].length; r = r.slice(p);
    if (m = /^\d+(\.\d+)?/.exec(r)) o.push([0, +m[0]]);
    else if (m = /^"(?:[^"]|"")*"/.exec(r)) o.push([1, m[0].slice(1, -1).replaceAll('""', '"')]);
    else if (m = /^\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?(?![A-Za-z0-9_.(])/.exec(r)) o.push([2, m[0].replaceAll('$', '')]);
    else if (m = /^[A-Za-z_][A-Za-z0-9_.]*/.exec(r)) o.push([3, m[0].toUpperCase()]);
    else { m = /^(<>|<=|>=|[-+*/^&=<>%(),])/.exec(r); o.push([4, m[0]]); }
    i += p + m[0].length;
  }
  return o;
}
function ps(s) {
  const t = tk(s); let i = 0;
  const op = (v) => t[i] !== undefined && t[i][0] == 4 && t[i][1] == v;
  const bn = (nx, os) => () => { let a = nx(); while (t[i] !== undefined && t[i][0] == 4 && os.includes(t[i][1])) { const o = t[i++][1]; a = { k: 'b', o, a, b: nx() }; } return a; };
  function pr() {
    const x = t[i++];
    if (x[0] < 2) return { k: 'l', v: x[1] };
    if (x[0] == 2) {
      const [p, q] = x[1].split(':'), a = CO(p);
      if (q === undefined) return { k: 'r', c: a.c, r: a.r };
      const b = CO(q);
      return { k: 'g', c1: Math.min(a.c, b.c), r1: Math.min(a.r, b.r), c2: Math.max(a.c, b.c), r2: Math.max(a.r, b.r) };
    }
    if (x[0] == 3) {
      if (op('(')) {
        i++; const a = [];
        if (!op(')')) { a.push(cm()); while (op(',')) { i++; a.push(cm()); } }
        i++; return { k: 'f', n: x[1], a };
      }
      return x[1] == 'TRUE' ? { k: 'l', v: true } : x[1] == 'FALSE' ? { k: 'l', v: false } : { k: 'n' };
    }
    const e = cm(); i++; return e;
  }
  function un() { if (op('-') || op('+')) { const o = t[i++][1]; return { k: 'u', o, a: un() }; } return pr(); }
  function pc() { let a = un(); while (op('%')) { i++; a = { k: '%', a }; } return a; }
  const pw = bn(pc, ['^']), mu = bn(pw, ['*', '/']), ad = bn(mu, ['+', '-']), ct = bn(ad, ['&']), cm = bn(ct, ['=', '<>', '<', '>', '<=', '>=']);
  return cm();
}
// Proleptic Gregorian day numbers (Hinnant): serial 0 = 30 Dec 1899, serial 61 = 1 Mar 1900, as in Excel.
const DF = (y, m, d) => { y -= m <= 2 ? 1 : 0; const e = Math.floor(y / 400), o = y - e * 400; return e * 146097 + o * 365 + Math.floor(o / 4) - Math.floor(o / 100) + Math.floor((153 * (m + (m > 2 ? -3 : 9)) + 2) / 5) + d - 1 - 719468; };
const CF = (z) => { z += 719468; const e = Math.floor(z / 146097), d = z - e * 146097, o = Math.floor((d - Math.floor(d / 1460) + Math.floor(d / 36524) - Math.floor(d / 146096)) / 365), w = d - (365 * o + Math.floor(o / 4) - Math.floor(o / 100)), p = Math.floor((5 * w + 2) / 153), m = p + (p < 10 ? 3 : -9); return [o + e * 400 + (m <= 2 ? 1 : 0), m, w - Math.floor((153 * p + 2) / 5) + 1]; };
const EP = DF(1899, 12, 30);
function evaluate(cells) {
  const at = new Map(), key = (c, r) => r * 32 + c;
  for (const x of cells) {
    const f = x.content.startsWith('=');
    at.set(key(x.c, x.r), { ...x, f, ast: f ? ps(x.content.slice(1)) : null, v: f ? undefined : con(x.content) });
  }
  function con(s) {
    if (s.startsWith("'")) return s.slice(1);
    if (s == 'TRUE') return true;
    if (s == 'FALSE') return false;
    return /^-?\d+(\.\d+)?$/.test(s) ? +s : s;
  }
  // Static reference graph: formula cells on a cycle are #CIRC! (Tarjan).
  const forms = [...at.values()].filter((x) => x.f), deps = new Map(), circ = new Set();
  const col = (n, o) => {
    if (n.k == 'r') { const g = at.get(key(n.c, n.r)); if (g && g.f) o.add(g); }
    else if (n.k == 'g') for (let r = n.r1; r <= n.r2; r++) for (let c = n.c1; c <= n.c2; c++) { const g = at.get(key(c, r)); if (g && g.f) o.add(g); }
    else if (n.k == 'b') { col(n.a, o); col(n.b, o); }
    else if (n.k == 'u' || n.k == '%') col(n.a, o);
    else if (n.k == 'f') for (const a of n.a) col(a, o);
  };
  for (const f of forms) { const o = new Set(); col(f.ast, o); deps.set(f, [...o]); }
  {
    let n = 0; const idx = new Map(), low = new Map(), on = new Set(), st = [];
    const vis = (v) => {
      idx.set(v, n); low.set(v, n); n++; st.push(v); on.add(v);
      for (const w of deps.get(v)) {
        if (!idx.has(w)) { vis(w); low.set(v, Math.min(low.get(v), low.get(w))); }
        else if (on.has(w)) low.set(v, Math.min(low.get(v), idx.get(w)));
      }
      if (low.get(v) == idx.get(v)) {
        const cp = []; let w;
        do { w = st.pop(); on.delete(w); cp.push(w); } while (w !== v);
        if (cp.length > 1 || deps.get(v).includes(v)) for (const x of cp) circ.add(x);
      }
    };
    for (const f of forms) if (!idx.has(f)) vis(f);
  }
  const fin = (x) => (Number.isFinite(x) ? x : E(NU));
  function cv(c, r) {
    const x = at.get(key(c, r));
    if (x === undefined) return null;
    if (!x.f) return x.v;
    if (circ.has(x)) return E(CI);
    if (x.v === undefined) { const v = ev(x.ast); x.v = v === null ? 0 : v; }
    return x.v;
  }
  const NT = /^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
  function tn(v) {
    if (typeof v == 'number') return v;
    if (v === null) return 0;
    if (XE(v)) return v;
    if (typeof v == 'boolean') return v ? 1 : 0;
    const m = NT.exec(v);
    return m === null ? E(VL) : m[2] == '%' ? +m[1] / 100 : +m[1];
  }
  function tt(v) {
    if (typeof v == 'string') return v;
    if (v === null) return '';
    if (XE(v)) return v;
    if (typeof v == 'boolean') return v ? 'TRUE' : 'FALSE';
    return v === 0 ? '0' : String(Number(v.toPrecision(15)));
  }
  function tb(v) {
    if (typeof v == 'boolean') return v;
    if (XE(v)) return v;
    if (v === null) return false;
    if (typeof v == 'number') return v !== 0;
    const u = v.toUpperCase();
    return u == 'TRUE' ? true : u == 'FALSE' ? false : E(VL);
  }
  const rk = (v) => (typeof v == 'number' ? 0 : typeof v == 'string' ? 1 : 2);
  function od(a, b) {
    if (a === null || b === null) {
      if (a === null && b === null) return 0;
      if (a === null) a = typeof b == 'number' ? 0 : typeof b == 'string' ? '' : false;
      else b = typeof a == 'number' ? 0 : typeof a == 'string' ? '' : false;
    }
    const ra = rk(a), rb = rk(b);
    if (ra !== rb) return ra < rb ? -1 : 1;
    if (ra == 1) { const x = a.toLowerCase(), y = b.toLowerCase(); return x < y ? -1 : x > y ? 1 : 0; }
    const x = +a, y = +b;
    return x < y ? -1 : x > y ? 1 : 0;
  }
  const ro = (n) => (n.k == 'g' ? n : n.k == 'r' ? { c1: n.c, r1: n.r, c2: n.c, r2: n.r } : null);
  function cs(q) { const o = []; for (let r = q.r1; r <= q.r2; r++) for (let c = q.c1; c <= q.c2; c++) o.push(cv(c, r)); return o; }
  function ns(a) {
    const o = [];
    for (const x of a) {
      const q = ro(x);
      if (q !== null) { for (const v of cs(q)) { if (XE(v)) return v; if (typeof v == 'number') o.push(v); } }
      else { const v = tn(ev(x)); if (XE(v)) return v; o.push(v); }
    }
    return o;
  }
  function lk(v, list, t) {
    let f = -1;
    for (let k = 0; k < list.length; k++) {
      const x = list[k];
      if (x === null || XE(x) || rk(x) !== rk(v)) continue;
      const o = od(x, v);
      if (t == 0) { if (o == 0) return k; }
      else if (t == 1 ? o <= 0 : o >= 0) f = k;
      else break;
    }
    return f;
  }
  const wh = (v) => (XE(v) ? v : Math.trunc(v)), ac = (a, lo, hi) => a.length >= lo && a.length <= hi;
  const agg = (a, mode) => {
    const xs = ns(a); if (XE(xs)) return xs;
    let s = 0; for (const x of xs) s += x;
    if (mode == 0) return fin(s);
    if (mode == 1) return xs.length == 0 ? E(DV) : fin(s / xs.length);
    let m = xs.length == 0 ? 0 : xs[0];
    for (const x of xs) if (mode == 2 ? x < m : x > m) m = x;
    return m;
  };
  const side = (a, l) => {
    if (!ac(a, 1, 2)) return E(VL);
    const t = tt(ev(a[0])); if (XE(t)) return t;
    const n = a.length == 2 ? wh(tn(ev(a[1]))) : 1;
    if (XE(n)) return n;
    if (n < 0) return E(VL);
    return l ? t.slice(0, n) : n == 0 ? '' : t.slice(-n);
  };
  const part = (a, k) => {
    if (!ac(a, 1, 1)) return E(VL);
    let n = tn(ev(a[0])); if (XE(n)) return n;
    n = Math.floor(n);
    return n < 61 || n > 2958465 ? E(NU) : CF(n + EP)[k];
  };
  const F = {
    SUM: (a) => agg(a, 0), AVERAGE: (a) => agg(a, 1), MIN: (a) => agg(a, 2), MAX: (a) => agg(a, 3),
    COUNT: (a) => {
      let n = 0;
      for (const x of a) {
        const q = ro(x);
        if (q !== null) { for (const v of cs(q)) if (typeof v == 'number') n++; continue; }
        const v = ev(x);
        if (typeof v == 'number') n++;
        else if (typeof v == 'boolean' || (typeof v == 'string' && !XE(tn(v)))) n++;
      }
      return n;
    },
    IF: (a) => {
      if (!ac(a, 2, 3)) return E(VL);
      const c = tb(ev(a[0])); if (XE(c)) return c;
      return c ? ev(a[1]) : a.length == 3 ? ev(a[2]) : false;
    },
    VLOOKUP: (a) => {
      if (!ac(a, 3, 4)) return E(VL);
      const v = ev(a[0]); if (XE(v)) return v;
      if (v === null) return E(NA);
      const q = ro(a[1]); if (q === null) return E(VL);
      const c = wh(tn(ev(a[2]))); if (XE(c)) return c;
      const ap = a.length == 4 ? tb(ev(a[3])) : true; if (XE(ap)) return ap;
      if (c < 1) return E(VL);
      if (c > q.c2 - q.c1 + 1) return E(RF);
      const k = lk(v, cs({ c1: q.c1, r1: q.r1, c2: q.c1, r2: q.r2 }), ap ? 1 : 0);
      return k < 0 ? E(NA) : cv(q.c1 + c - 1, q.r1 + k);
    },
    INDEX: (a) => {
      if (!ac(a, 2, 3)) return E(VL);
      const q = ro(a[0]); if (q === null) return E(VL);
      let r = wh(tn(ev(a[1]))); if (XE(r)) return r;
      let c = 1;
      if (a.length == 3) { c = wh(tn(ev(a[2]))); if (XE(c)) return c; }
      else if (q.r1 == q.r2 && q.c2 > q.c1) { c = r; r = 1; }
      if (r < 1 || c < 1) return E(VL);
      if (r > q.r2 - q.r1 + 1 || c > q.c2 - q.c1 + 1) return E(RF);
      return cv(q.c1 + c - 1, q.r1 + r - 1);
    },
    MATCH: (a) => {
      if (!ac(a, 2, 3)) return E(VL);
      const v = ev(a[0]); if (XE(v)) return v;
      if (v === null) return E(NA);
      const q = ro(a[1]); if (q === null) return E(VL);
      let t = 1;
      if (a.length == 3) { t = wh(tn(ev(a[2]))); if (XE(t)) return t; t = Math.sign(t); }
      if (q.r1 !== q.r2 && q.c1 !== q.c2) return E(NA);
      const k = lk(v, cs(q), t);
      return k < 0 ? E(NA) : k + 1;
    },
    CONCAT: (a) => {
      let s = '';
      for (const x of a) {
        const q = ro(x);
        for (const v of q !== null ? cs(q) : [ev(x)]) { const t = tt(v); if (XE(t)) return t; s += t; }
      }
      return s;
    },
    LEFT: (a) => side(a, true), RIGHT: (a) => side(a, false),
    LEN: (a) => { if (!ac(a, 1, 1)) return E(VL); const t = tt(ev(a[0])); return XE(t) ? t : t.length; },
    DATE: (a) => {
      if (!ac(a, 3, 3)) return E(VL);
      const p = [];
      for (const x of a) { const n = wh(tn(ev(x))); if (XE(n)) return n; p.push(n); }
      if (p[0] < 1900 || p[0] > 9999) return E(NU);
      const mo = p[0] * 12 + (p[1] - 1), yy = Math.floor(mo / 12), s = DF(yy, mo - yy * 12 + 1, 1) + (p[2] - 1) - EP;
      return s < 61 || s > 2958465 ? E(NU) : s;
    },
    YEAR: (a) => part(a, 0), MONTH: (a) => part(a, 1), DAY: (a) => part(a, 2),
  };
  function ev(n) {
    switch (n.k) {
      case 'l': return n.v;
      case 'r': return cv(n.c, n.r);
      case 'g': return E(VL);
      case 'n': return E(NM);
      case 'u': {
        if (n.o == '+') return ev(n.a);
        const x = tn(ev(n.a));
        return XE(x) ? x : x === 0 ? 0 : -x;
      }
      case '%': { const x = tn(ev(n.a)); return XE(x) ? x : x / 100; }
      case 'f': return Object.hasOwn(F, n.n) ? F[n.n](n.a) : E(NM);
      case 'b': return bin(n.o, ev(n.a), ev(n.b));
    }
  }
  function bin(op, a, b) {
    if (op == '&') { const s = tt(a); if (XE(s)) return s; const t = tt(b); return XE(t) ? t : s + t; }
    if (op == '=' || op == '<>' || op == '<' || op == '>' || op == '<=' || op == '>=') {
      if (XE(a)) return a;
      if (XE(b)) return b;
      const o = od(a, b);
      return op == '=' ? o == 0 : op == '<>' ? o !== 0 : op == '<' ? o < 0 : op == '>' ? o > 0 : op == '<=' ? o <= 0 : o >= 0;
    }
    const x = tn(a); if (XE(x)) return x;
    const y = tn(b); if (XE(y)) return y;
    if (op == '+') return fin(x + y);
    if (op == '-') return fin(x - y);
    if (op == '*') return fin(x * y);
    if (op == '/') return y === 0 ? E(DV) : fin(x / y);
    if (x === 0 && y === 0) return E(NU);
    if (x === 0 && y < 0) return E(DV);
    const p = Math.pow(x, y);
    return Number.isNaN(p) ? E(NU) : fin(p);
  }
  return (ref) => { const { c, r } = CO(ref); return cv(c, r); };
}
const fmt = (v) => XE(v) ? v.e : typeof v == 'boolean' ? (v ? 'TRUE' : 'FALSE') : typeof v == 'string' ? JSON.stringify(v) : v === null ? '0' : String(v === 0 ? 0 : v);
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input', O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of Rd(I).sort()) {
  const cells = [];
  for (const line of Rf(join(I, id, 'workbook.txt'), 'utf8').split('\n')) {
    if (line == '') continue;
    const tab = line.indexOf('\t'), m = /^([A-Z])([1-9]\d{0,2})$/.exec(line.slice(0, tab));
    cells.push({ ref: m[0], c: m[1].charCodeAt(0) - 64, r: +m[2], content: line.slice(tab + 1) });
  }
  const valueOf = evaluate(cells);
  Mk(join(O, id), { recursive: true });
  Wf(join(O, id, 'values.txt'), cells.filter((x) => x.content.startsWith('=')).map((x) => `${x.ref}\t${fmt(valueOf(x.ref))}\n`).join(''));
}
