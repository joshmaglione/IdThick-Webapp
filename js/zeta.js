// The mathematics of the web app, with no DOM: canonical forms of oriented
// trees, the binomial form of a stored denominator, LaTeX and Sage strings,
// and modular evaluation (used by the tests to check that what is
// displayed is the stored function). Shared by the page and by tests/*.mjs.

// ---------------------------------------------------------------- trees
// A port of trees.oriented_tree_form in the IdThick package: an AHU encoding
// rooted at the centre. It must produce exactly the Python string, since the
// exported data/m<m>/forms.json is keyed by it (tests/test_forms.mjs checks
// every stored tree). arcs are [a, b] with a -> b, meaning a < b in P.
export function orientedTreeForm(arcs, m) {
  const adj = Array.from({ length: m }, () => []);
  for (const [a, b] of arcs) {
    adj[a].push([b, "d"]);
    adj[b].push([a, "u"]);
  }
  const enc = (u, parent) => {
    const kids = [];
    for (const [c, tag] of adj[u]) if (c !== parent) kids.push(tag + enc(c, u));
    kids.sort();                       // ASCII only: same order as Python's sorted()
    return "(" + kids.join("") + ")";
  };
  const seen = new Array(m).fill(false);
  const forms = [];
  for (let s = 0; s < m; s++) {
    if (seen[s]) continue;
    const comp = [], stack = [s];
    seen[s] = true;
    while (stack.length) {
      const u = stack.pop();
      comp.push(u);
      for (const [c] of adj[u]) if (!seen[c]) { seen[c] = true; stack.push(c); }
    }
    const deg = new Map(comp.map((u) => [u, adj[u].length]));
    const removed = new Set();
    let layer = comp.filter((u) => deg.get(u) <= 1);
    let left = comp.length;
    while (left > 2) {
      left -= layer.length;
      const nxt = [];
      for (const u of layer) removed.add(u);
      for (const u of layer) {
        for (const [c] of adj[u]) {
          if (!removed.has(c)) {
            deg.set(c, deg.get(c) - 1);
            if (deg.get(c) === 1) nxt.push(c);
          }
        }
      }
      layer = nxt;
    }
    const centres = comp.filter((u) => !removed.has(u));
    if (centres.length === 1) {
      forms.push(enc(centres[0], -1));
    } else {
      const [c1, c2] = centres;
      const t12 = adj[c1].find(([c]) => c === c2)[1];
      const t21 = t12 === "d" ? "u" : "d";
      const f1 = "E" + t12 + enc(c1, c2) + enc(c2, c1);
      const f2 = "E" + t21 + enc(c2, c1) + enc(c1, c2);
      forms.push(f1 <= f2 ? f1 : f2);
    }
  }
  forms.sort();
  return forms.join("|");
}

// ------------------------------------------------------------ integers
export const big = (x) => BigInt(x);           // JSON holds numbers, or strings when > 2^53
const babs = (x) => (x < 0n ? -x : x);

export function cyclotomic(d, cache = cyclotomic.cache || (cyclotomic.cache = new Map())) {
  if (cache.has(d)) return cache.get(d);
  let num = [-1, ...new Array(d - 1).fill(0), 1];
  for (let e = 1; e < d; e++) {
    if (d % e) continue;
    const den = cyclotomic(e);
    const q = new Array(num.length - den.length + 1).fill(0);
    const r = num.slice();
    for (let i = q.length - 1; i >= 0; i--) {
      const c = r[i + den.length - 1];
      q[i] = c;
      if (c) for (let j = 0; j < den.length; j++) r[i + j] -= c * den[j];
    }
    num = q;
  }
  cache.set(d, num);
  return num;
}

// ------------------------------------------- the binomial form of a function
// A stored p-adic denominator is  c q^E t^F prod Phi_d(q^a t^b)^e  with (a, b)
// primitive. Along one direction u = q^a t^b, prod_d Phi_d(u)^{e_d} is written
// as a product of binomials prod_g (u^g - 1)^{c_g}, going down from the
// largest d: c_d = e_d - sum_{g > d, d | g} c_g. If that is negative (the
// numerator cancelled part of a binomial), c_d = 0 instead: the binomials
// above hold Phi_d(u) more often than D does, so numerator and denominator are
// both multiplied by the difference, recorded in `extra`. Since
// u^g - 1 = -(1 - u^g), the numerator also changes sign once per binomial.
export function padicDenominator(den) {
  const byDir = new Map();
  for (const [a, b, d, e] of den.cyc) {
    const key = a + "," + b;
    if (!byDir.has(key)) byDir.set(key, { a, b, e: new Map() });
    byDir.get(key).e.set(d, e);
  }
  const factors = [], extra = [];
  let flips = 0;
  for (const { a, b, e } of byDir.values()) {
    const top = Math.max(...e.keys());
    const c = new Map();
    for (let g = top; g >= 1; g--) {
      let v = e.get(g) || 0;
      for (const [h, ch] of c) if (h > g && h % g === 0) v -= ch;
      c.set(g, Math.max(0, v));
      if (v < 0) extra.push({ a, b, d: g, e: -v });
    }
    for (const [g, cg] of c) {
      if (cg > 0) {
        factors.push({ A: g * a, B: g * b, e: cg });
        flips += cg;
      }
    }
  }
  factors.sort((x, y) => x.B - y.B || x.A - y.A);
  return { c: big(den.c), E: den.E, F: den.F, factors, extra, sign: flips % 2 ? -1n : 1n };
}

// The numerator to go with those binomials: the stored rows [t-degree, lowest
// q-degree, coefficients] times the extra cyclotomic factors, if any. The sign
// is left to the caller, as model.sign.
export function padicNumerator(num, model) {
  if (!model.extra.length) return num;
  let X = [[0, 0, 1n]];                       // prod of the extras: [i, j, coefficient]
  for (const { a, b, d, e } of model.extra) {
    const phi = cyclotomic(d);
    for (let k = 0; k < e; k++) {
      const acc = new Map();
      for (const [i, j, x] of X) {
        phi.forEach((p, s) => {
          if (!p) return;
          const key = `${i + s * a},${j + s * b}`;
          acc.set(key, (acc.get(key) || 0n) + x * BigInt(p));
        });
      }
      X = [...acc].filter(([, x]) => x !== 0n).map(([key, x]) => [...key.split(",").map(Number), x]);
    }
  }
  const rows = new Map();                     // t-degree -> {lo, hi, cs}
  for (const [j, lo, cs] of num) {
    for (const [di, dj] of X) {
      const r = rows.get(j + dj) || { lo: Infinity, hi: -Infinity };
      r.lo = Math.min(r.lo, lo + di);
      r.hi = Math.max(r.hi, lo + di + cs.length - 1);
      rows.set(j + dj, r);
    }
  }
  for (const r of rows.values()) r.cs = new Array(r.hi - r.lo + 1).fill(0n);
  for (const [j, lo, cs] of num) {
    const bs = cs.map(big);
    for (const [di, dj, x] of X) {
      const r = rows.get(j + dj), off = lo + di - r.lo;
      for (let k = 0; k < bs.length; k++) if (bs[k]) r.cs[off + k] += bs[k] * x;
    }
  }
  const out = [];
  for (const j of [...rows.keys()].sort((x, y) => x - y)) {
    const { lo, cs } = rows.get(j);
    let a = 0, b = cs.length - 1;
    while (a <= b && cs[a] === 0n) a++;
    while (b >= a && cs[b] === 0n) b--;
    if (a <= b) out.push([j, lo + a, cs.slice(a, b + 1)]);
  }
  return out;
}

// What the page shows for a p-adic record: the binomial denominator (model),
// its numerator and sign, the numerator's number of terms, and the degrees
// [N in q, N in t, D in q, D in t] of the pair as shown.
export function padicShown(rec) {
  const model = padicDenominator(rec.den);
  const num = padicNumerator(rec.num, model);
  let terms = rec.terms, nq = rec.deg[0], nt = rec.deg[1];
  if (num !== rec.num) {
    terms = 0; nq = 0; nt = 0;
    for (const [j, lo, cs] of num) {
      for (const c of cs) if (c !== 0n) terms++;
      nq = Math.max(nq, lo + cs.length - 1);
      nt = Math.max(nt, j);
    }
  }
  const dq = model.E + model.factors.reduce((s, f) => s + f.A * f.e, 0);
  const dt = model.F + model.factors.reduce((s, f) => s + f.B * f.e, 0);
  return { model, num, sign: model.sign, terms, deg: [nq, nt, dq, dt] };
}

// ---------------------------------------------------------------- LaTeX
const pw = (v, e) => (e === 0 ? "" : e === 1 ? v : `${v}^{${e}}`);
const monoQT = (i, j) => pw("q", i) + pw("t", j);

function termTeX(c, mono, first) {
  const neg = c < 0n;
  const a = babs(c);
  const body = mono === "" ? a.toString() : (a === 1n ? "" : a.toString()) + mono;
  if (first) return (neg ? "-" : "") + body;
  return (neg ? " - " : " + ") + body;
}

// sum of c_i v^i for coefficient list cs starting at lo (sign: 1n or -1n)
export function polyTeX(lo, cs, v, sign = 1n, suffix = "", limit = Infinity) {
  let s = "", n = 0;
  for (let k = 0; k < cs.length; k++) {
    const c = big(cs[k]) * sign;
    if (c === 0n) continue;
    if (n === limit) break;
    s += termTeX(c, pw(v, lo + k) + suffix, n === 0);
    n++;
  }
  return s || "0";
}

export function padicNumeratorTeX(num, sign = 1n) {
  let s = "", n = 0;
  for (const [j, lo, cs] of num) {
    for (let k = 0; k < cs.length; k++) {
      const c = big(cs[k]) * sign;
      if (c === 0n) continue;
      s += termTeX(c, monoQT(lo + k, j), n === 0);
      n++;
    }
  }
  return s || "0";
}

// The compressed numerator: its first k and last k nonzero terms, in display
// order (t-degree, then q-degree; s-degree for topological), as
// [coefficient, monomial TeX]. `all` is set, with every term in `head`, when
// there are too few terms for "..." to save anything.
export function numeratorEnds(rec, kind, sign = 1n, k = 6) {
  const rows = kind === "padic" ? rec.num : [[0, rec.num[0], rec.num[1]]];
  const mono = kind === "padic" ? monoQT : (i) => pw("s", i);
  const cap = 2 * k + 2;
  const head = [];
  scan: for (const [j, lo, cs] of rows) {
    for (let a = 0; a < cs.length; a++) {
      const c = big(cs[a]) * sign;
      if (c === 0n) continue;
      head.push([c, mono(lo + a, j)]);
      if (head.length > cap) break scan;
    }
  }
  if (head.length <= cap) return { head, tail: [], all: true };
  head.length = k;
  const tail = [];
  back: for (let r = rows.length - 1; r >= 0; r--) {
    const [j, lo, cs] = rows[r];
    for (let a = cs.length - 1; a >= 0; a--) {
      const c = big(cs[a]) * sign;
      if (c === 0n) continue;
      tail.push([c, mono(lo + a, j)]);
      if (tail.length === k) break back;
    }
  }
  tail.reverse();
  return { head, tail, all: false };
}

export function endsTeX({ head, tail, all }) {
  const part = (ts, lead) => ts.map(([c, m], i) => termTeX(c, m, lead && i === 0)).join("");
  if (all) return part(head, true) || "0";
  return part(head, true) + " + \\cdots" + part(tail, false);
}

// A factored numerator {c, f: [[factor, exponent], ...]} (build/factor.py),
// each factor in the record's own format: the constant (left out when it is 1),
// then the factors, in parentheses unless they are a single term. With k, a
// factor of more than 2k + 2 terms is shortened to its first and last k terms,
// as numeratorEnds does. sep goes between factors.
export function factoredTeX(fac, kind, k = Infinity, sep = "") {
  const c = big(fac.c);
  const parts = fac.f.map(([g, e]) => {
    const ends = numeratorEnds({ num: g }, kind, 1n, k);
    const body = endsTeX(ends);
    if (ends.all && ends.head.length === 1) return e === 1 ? body : `{${body}}^{${e}}`;
    return e === 1 ? `(${body})` : `(${body})^{${e}}`;
  });
  return (c === 1n ? "" : c === -1n ? "-" : c.toString()) + parts.join(sep);
}

const uTeX = (a, b) => monoQT(a, b);
const powTeX = (base, e) => (e === 1 ? base : `${base}^{${e}}`);

// sep goes between factors; "\\allowbreak " lets a long product wrap.
export function padicDenominatorTeX(model, sep = "") {
  const parts = [];
  if (model.c !== 1n) parts.push(model.c.toString());
  const mono = monoQT(model.E, model.F);
  if (mono) parts.push(mono);
  for (const f of model.factors) parts.push(powTeX(`(1 - ${uTeX(f.A, f.B)})`, f.e));
  return joinFactors(parts, sep);
}

// With a separator, each factor is braced so that a line never breaks inside it.
const joinFactors = (parts, sep) => (parts.length ? (sep ? parts.map((p) => `{${p}}`).join(sep) : parts.join("")) : "1");

export function topDenominatorTeX(den, sep = "") {
  const parts = [];
  const c = big(den.c);
  if (c !== 1n) parts.push(c.toString());
  if (den.K) parts.push(pw("s", den.K));
  const lin = [...den.lin].sort((x, y) => x[0] / x[1] - y[0] / y[1]);
  for (const [a, b, e] of lin) {
    const bs = b === 1 ? "s" : `${b}s`;
    const f = a < 0 ? `(${bs} + ${-a})` : `(${bs} - ${a})`;
    parts.push(powTeX(f, e));
  }
  return joinFactors(parts, sep);
}

export function topNumeratorTeX(num) {
  const [lo, cs] = num;
  return polyTeX(lo, cs, "s");
}

export function fracTeX(a, b) {
  if (b === 1) return `${a}`;
  return a < 0 ? `-\\tfrac{${-a}}{${b}}` : `\\tfrac{${a}}{${b}}`;
}

// zeta: the TeX of the function's name, e.g. \zeta_{P_{5,16},\,2,\,\mathfrak{o}}
// fe = [sign, a, b] says W(q^{-1}, t^{-1}) = sign q^a t^b W(q, t) for the
// rational function W = N / D. With t = q^{-s} that is
//   zeta(s)|_{q -> q^{-1}} = sign q^{a - bs} zeta(s).
export function functionalEquationTeX(fe, zeta = "\\zeta") {
  if (!fe) return null;
  const [sgn, a, b] = fe.map(Number);
  let e = a ? String(a) : "";
  if (b) {
    const c = Math.abs(b) === 1 ? "" : String(Math.abs(b));
    e += e ? ` ${b > 0 ? "-" : "+"} ${c}s` : `${b > 0 ? "-" : ""}${c}s`;
  }
  const factor = e ? `q^{${e}}\\,` : "";
  return `\\left.${zeta}(s)\\right|_{q \\to q^{-1}} = ${sgn < 0 ? "-" : ""}${factor}${zeta}(s)`;
}

// ----------------------------------------------------------------- Sage
function sagePoly(terms) {
  let s = "";
  for (const [c, mono] of terms) {
    if (c === 0n) continue;
    const a = babs(c);
    const body = mono ? (a === 1n ? mono : `${a}*${mono}`) : a.toString();
    s += s === "" ? (c < 0n ? "-" : "") + body : (c < 0n ? " - " : " + ") + body;
  }
  return s || "0";
}
const sm = (v, e) => (e === 0 ? "" : e === 1 ? v : `${v}^${e}`);
const smQT = (i, j) => [sm("q", i), sm("t", j)].filter(Boolean).join("*");

export function padicSage({ num, model }) {
  const terms = [];
  for (const [j, lo, cs] of num) {
    for (let k = 0; k < cs.length; k++) terms.push([big(cs[k]) * model.sign, smQT(lo + k, j)]);
  }
  const d = [];
  if (model.c !== 1n) d.push(model.c.toString());
  if (model.E || model.F) d.push(smQT(model.E, model.F));
  for (const f of model.factors) {
    const base = `(1 - ${smQT(f.A, f.B)})`;
    d.push(f.e === 1 ? base : `${base}^${f.e}`);
  }
  return `R.<q,t> = ZZ[]\nZ = (${sagePoly(terms)}) / (${d.join("*") || "1"})\n`;
}

export function topSage(rec) {
  const [lo, cs] = rec.num;
  const terms = cs.map((c, k) => [big(c), sm("s", lo + k)]);
  const d = [];
  const c = big(rec.den.c);
  if (c !== 1n) d.push(c.toString());
  if (rec.den.K) d.push(sm("s", rec.den.K));
  for (const [a, b, e] of rec.den.lin) {
    const f = `(${b === 1 ? "s" : b + "*s"} ${a < 0 ? "+ " + -a : "- " + a})`;
    d.push(e === 1 ? f : `${f}^${e}`);
  }
  return `R.<s> = ZZ[]\nZ = (${sagePoly(terms)}) / (${d.join("*") || "1"})\n`;
}

// ------------------------------------------------ evaluation mod a prime
export function modpow(b, e, p) {
  b %= p; if (b < 0n) b += p;
  let r = 1n;
  e = BigInt(e);
  while (e > 0n) {
    if (e & 1n) r = (r * b) % p;
    b = (b * b) % p;
    e >>= 1n;
  }
  return r;
}
const mod = (x, p) => ((x % p) + p) % p;
const inv = (x, p) => modpow(x, p - 2n, p);

function phiAt(d, u, p) {
  let w = 0n;
  const cs = cyclotomic(d);
  for (let i = cs.length - 1; i >= 0; i--) w = mod(w * u + BigInt(cs[i]), p);
  return w;
}

export function evalPadicNum(num, x, t, p) {
  let acc = 0n;
  for (const [j, lo, cs] of num) {
    const tj = modpow(t, j, p);
    let xi = modpow(x, lo, p);
    for (const c of cs) {
      acc = mod(acc + big(c) * xi % p * tj, p);
      xi = xi * x % p;
    }
  }
  return acc;
}

export function evalPadicDenStored(den, x, t, p) {
  let v = mod(big(den.c) * modpow(x, den.E, p) % p * modpow(t, den.F, p), p);
  for (const [a, b, d, e] of den.cyc) {
    v = v * modpow(phiAt(d, modpow(x, a, p) * modpow(t, b, p) % p, p), e, p) % p;
  }
  return v;
}

export function evalPadicDenModel(model, x, t, p) {
  let v = mod(model.c * modpow(x, model.E, p) % p * modpow(t, model.F, p), p);
  for (const f of model.factors) {
    v = v * modpow(mod(1n - modpow(x, f.A, p) * modpow(t, f.B, p), p), f.e, p) % p;
  }
  return v;
}

export function evalTopNum(num, s, p) {
  const [lo, cs] = num;
  let acc = 0n, sp = modpow(s, lo, p);
  for (const c of cs) { acc = mod(acc + big(c) * sp, p); sp = sp * s % p; }
  return acc;
}

export function evalTopDen(den, s, p) {
  let v = mod(big(den.c) * modpow(s, den.K, p), p);
  for (const [a, b, e] of den.lin) v = v * modpow(mod(BigInt(b) * s - BigInt(a), p), e, p) % p;
  return v;
}

// The stored fingerprint, recomputed (database.fingerprint in the package):
// Z at a fixed point modulo two primes, packed as (v1 << 31) | v2.
export const FP_PRIMES = [2147483647n, 2147483629n];
export function fingerprint(evalZ, denNonzero, kind) {
  const vals = [];
  for (const p of FP_PRIMES) {
    let got = null;
    for (let k = 0; k < 64; k++) {
      const x = kind === "padic" ? modpow(3n, 1000 + 2 * k, p) : 1n;
      const t = kind === "padic" ? modpow(5n, 1001 + 2 * k, p) : modpow(7n, 1000 + k, p);
      if (denNonzero(x, t, p)) { got = evalZ(x, t, p); break; }
    }
    if (got === null) throw new Error("no fingerprint point");
    vals.push(got);
  }
  return (vals[0] << 31n) | vals[1];
}

export function divmod(n, d, p) { return n * inv(d, p) % p; }

// ----------------------------------------------------- coincidence residue
// The value of (1 - t)^{mn} Z(q, t) at q = t = 1 (local), and of
// s^{-mn} Z(1/s) at s = 0 (topological), which is (e(P)/m!)^n for every tree
// P on m elements, e(P) its number of linear extensions. The page shows it
// from e(P); tests/test_values.mjs checks it against every stored function.

const bgcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
function lowest(num, den) {               // [num, den] in lowest terms, den > 0
  if (den < 0n) { num = -num; den = -den; }
  const g = bgcd(num, den) || 1n;
  return [num / g, den / g];
}

// The linear extensions of the poset with cover relations arcs [a, b] (a < b)
// on 0..m-1, counted over its down-sets: an element can come next once
// everything it covers has come.
export function linearExtensions(arcs, m) {
  const covers = new Array(m).fill(0);
  for (const [a, b] of arcs) covers[b] |= 1 << a;
  const ways = new Array(1 << m).fill(0n);
  ways[0] = 1n;
  for (let S = 0; S < 1 << m; S++) {
    if (ways[S] === 0n) continue;
    for (let v = 0; v < m; v++) {
      if (!((S >> v) & 1) && (covers[v] & S) === covers[v]) ways[S | (1 << v)] += ways[S];
    }
  }
  return ways[(1 << m) - 1];
}

// (e(P)/m!)^n: { e, mfact, num, den }, num/den in lowest terms.
export function coincidence(arcs, m, n) {
  const e = linearExtensions(arcs, m);
  let mfact = 1n;
  for (let k = 2n; k <= BigInt(m); k++) mfact *= k;
  const [a, b] = lowest(e, mfact);
  return { e, mfact, num: a ** BigInt(n), den: b ** BigInt(n) };
}

// p(t) / (t - 1) for p(1) = 0, coefficients low degree first.
function divideByTMinus1(p) {
  const q = new Array(p.length - 1).fill(0n);
  let carry = 0n;
  for (let i = p.length - 1; i >= 1; i--) { carry += p[i]; q[i - 1] = carry; }
  return q;
}

// [(1 - t)^{mn} Z(q, t)] at q = t = 1, from a stored p-adic record, as
// [num, den] in lowest terms; null unless Z(1, t) has a pole of order exactly
// mn at t = 1 (so the value is finite and non-zero).
export function padicCoincidence(rec, m, n) {
  const top = rec.num.reduce((k, [j]) => Math.max(k, j), 0);
  let N = new Array(top + 1).fill(0n);                    // N(1, t)
  for (const [j, , cs] of rec.num) for (const c of cs) N[j] += big(c);
  const at1 = (p) => p.reduce((s, c) => s + c, 0n);
  let r = 0;                                              // N(1, t) = (t - 1)^r N~(t)
  while (N.length > 1 && at1(N) === 0n) { N = divideByTMinus1(N); r++; }
  if (at1(N) === 0n) return null;
  // D(1, t) = c t^F prod Phi_d(t^b)^e, and Phi_1(t^b) = t^b - 1 is (t - 1)
  // times a polynomial worth b at t = 1; Phi_d(1) != 0 for d > 1
  let k = 0, D = big(rec.den.c);
  for (const [, b, d, e] of rec.den.cyc) {
    if (d === 1) {
      if (b === 0) return null;
      k += e;
      D *= BigInt(b) ** BigInt(e);
    } else {
      D *= BigInt(cyclotomic(d).reduce((s, c) => s + c, 0)) ** BigInt(e);
    }
  }
  if (r + m * n !== k) return null;
  return lowest(at1(N) * ((m * n) % 2 ? -1n : 1n), D);    // (1 - t)^{mn} = (-1)^{mn} (t - 1)^{mn}
}

// [s^{-mn} Z(1/s)] at s = 0 from a stored topological record: the ratio of the
// leading coefficients, if deg D - deg N = mn; else null.
export function topCoincidence(rec, m, n) {
  const [lo, cs] = rec.num;
  let k = cs.length - 1;
  while (k >= 0 && big(cs[k]) === 0n) k--;
  if (k < 0) return null;
  let degD = rec.den.K, lcD = big(rec.den.c);
  for (const [, b, e] of rec.den.lin) { degD += e; lcD *= BigInt(b) ** BigInt(e); }
  if (degD - (lo + k) !== m * n) return null;
  return lowest(big(cs[k]), lcD);
}
