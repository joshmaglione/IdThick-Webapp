// The page: the quiver editor on the left, its zeta functions on the right.
import { TreeEditor, TOUCH } from "./editor.js";
import { Slider } from "./slider.js";
import { SHAPES, sizes, drawGlyph } from "./shapes.js";
import * as Z from "./zeta.js";

const $ = (s) => document.querySelector(s);
let maxM = 8;                 // the most vertices: index.json's max_m, once it has loaded
const FULL_LIMIT = 240;       // numerators with at most this many terms are shown whole
const ROW_LIMIT = 300;        // longer rows show this many terms until expanded
const COMPACT_TERMS = 6;      // the compressed numerator shows this many terms at each end
const FRACTION_TERMS = 40;    // Z is tried as one fraction with at most this many
const FRACTION_FACTORS = 14;  //   numerator terms and denominator factors, and kept if it fits
const POLE_LIMIT = 12;        // more poles than this are folded away

// numExpanded, polesExpanded: shown in full; reset whenever the tree changes.
// polesVisual: the poles drawn on the number line instead of listed (kept).
// numFactored: numerators that factor are shown factored (kept).
const state = { n: 2, kind: "padic", numExpanded: false, polesExpanded: false, polesVisual: false,
  numFactored: false };
let index = null;
let current = null;           // {m, idx}: the tree whose functions are shown
let problem = "";             // why there is none, for the results card
let ticket = 0;
let pieces = 0;               // pieces of the drawing
let editorState = { vertices: 0, selected: false, hover: null };

// ---------------------------------------------------------------- utils
async function getJSON(url) {
  const r = await fetch(url);
  if (!r.ok) throw new Error(`${url}: HTTP ${r.status}`);
  return r.json();
}

const katexReady = new Promise((resolve) => {
  const check = () => (window.katex ? resolve(window.katex) : setTimeout(check, 20));
  check();
});

// The page's own text (index.html) writes maths as \( ... \) inline and
// \[ ... \] displayed, like LaTeX; KaTeX's auto-render sets it once at start.
// Only those two pairs: a dollar sign stays a dollar sign.
const MATH_DELIMITERS = [
  { left: "\\(", right: "\\)", display: false },
  { left: "\\[", right: "\\]", display: true },
];

function tex(node, src, { display = false, html = false } = {}) {
  if (!window.katex) { node.textContent = src; return node; }
  window.katex.render(src, node, {
    displayMode: display, throwOnError: false, output: html ? "html" : "htmlAndMathml",
  });
  return node;
}

// Text with $...$ for math, e.g. "degree 4 in $q$": the math is set with
// KaTeX, the rest as plain text.
function prose(node, s) {
  s.split("$").forEach((part, i) => {
    if (i % 2) tex(node.appendChild(h("span")), part);
    else if (part) node.append(part);
  });
  return node;
}

function h(tag, cls, text) {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text !== undefined) e.textContent = text;
  return e;
}

let toastTimer = null;
function toast(msg) {
  const t = $("#toast");
  t.textContent = msg;
  t.classList.add("show");
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => t.classList.remove("show"), 2600);
}

async function copy(text, done) {
  try {
    await navigator.clipboard.writeText(text);
    toast(done);
  } catch {
    toast("Copying was blocked by the browser");
  }
}

const fmt = (x) => Number(x).toLocaleString();
const clamp = (x, lo, hi) => Math.min(hi, Math.max(lo, x));
const vertices = (m) => `${m} ${m === 1 ? "vertex" : "vertices"}`;
const lastM = () => maxM;

// ------------------------------------------------------------------ data
// data/m<m>/index.json: the trees on m vertices (their forms, arcs, and where
// each function is); data/m<m>/b<b>.bin: buckets of functions, gzip-compressed
// JSON lists (see build/export.py). The last BUCKETS_KEPT buckets are kept.
const BUCKETS_KEPT = 48;
const mIndexes = new Map();   // m -> promise of {forms: Map form -> idx, arcs, loc, parts}
const buckets = new Map();    // "m/b" -> promise of a list of records, oldest first

function mIndex(m) {
  if (!mIndexes.has(m)) {
    const p = getJSON(`data/m${m}/index.json`)
      .then((I) => ({ ...I, forms: new Map(I.forms.map((f, i) => [f, i])) }));
    p.catch(() => mIndexes.delete(m));           // try again next time
    mIndexes.set(m, p);
  }
  return mIndexes.get(m);
}

function bucket(m, b, parts) {
  const key = `${m}/${b}`;
  let p = buckets.get(key);
  if (p) {
    buckets.delete(key);                         // now the most recently used
  } else {
    const names = parts > 1 ? Array.from({ length: parts }, (_, k) => `b${b}.${k}.bin`) : [`b${b}.bin`];
    p = Promise.all(names.map((f) => getBytes(`data/m${m}/${f}`))).then(unzipJSON);
    p.catch(() => buckets.delete(key));
  }
  buckets.set(key, p);
  while (buckets.size > BUCKETS_KEPT) buckets.delete(buckets.keys().next().value);
  return p;
}

async function getBytes(url) {
  const r = await fetch(url);
  if (!r.ok) throw new Error(`${url}: HTTP ${r.status}`);
  return new Uint8Array(await r.arrayBuffer());
}

// The parts of a gzip file, joined, unzipped by the browser, and parsed. (If a
// server has already unzipped it on the way, it is parsed as it is.)
async function unzipJSON(chunks) {
  const all = new Uint8Array(chunks.reduce((k, c) => k + c.length, 0));
  let at = 0;
  for (const c of chunks) { all.set(c, at); at += c.length; }
  const text = all[0] === 0x1f && all[1] === 0x8b
    ? await new Response(new Blob([all]).stream().pipeThrough(new DecompressionStream("gzip"))).text()
    : new TextDecoder().decode(all);
  return JSON.parse(text);
}

// The stored function of P_{m,idx} of this kind and rank, or null if there is none.
async function fnRecord(m, idx, kind, n) {
  const I = await mIndex(m);
  const kinds = (index && index.kinds) || ["padic", "topological"];
  const at = I.loc[idx]?.[kinds.indexOf(kind)]?.[n - 1];
  if (!at) return null;
  const [b, i] = at;
  return (await bucket(m, b, I.parts[b]))[i];
}

// Whether the numerator as shown factors (build/factor.py): data/m<m>/factors.json
// has, by bucket and position, 0 (a constant), 1 (irreducible) or 2 (it
// factors); data/m<m>/f<b>.bin has the factors of bucket b, fetched only to
// show them. Null when there is no file, as with an export not yet factored.
const factorFiles = new Map();   // m -> promise of factors.json, or null
const factorLists = new Map();   // "m/b" -> promise of the factors of bucket b
async function factorInfo(m, idx, kind, n, withList) {
  const I = await mIndex(m);
  const kinds = (index && index.kinds) || ["padic", "topological"];
  const at = I.loc[idx]?.[kinds.indexOf(kind)]?.[n - 1];
  if (!at) return null;
  const [b, i] = at;
  if (!factorFiles.has(m)) factorFiles.set(m, getJSON(`data/m${m}/factors.json`).catch(() => null));
  const status = (await factorFiles.get(m))?.s?.[b]?.[i];
  if (status == null) return null;
  if (status !== 2 || !withList) return { status, list: null };
  const key = `${m}/${b}`;
  if (!factorLists.has(key)) {
    const p = getBytes(`data/m${m}/f${b}.bin`).then((bytes) => unzipJSON([bytes]));
    p.catch(() => factorLists.delete(key));
    factorLists.set(key, p);
  }
  return { status, list: (await factorLists.get(key))[i] };
}

// --------------------------------------------------------------- shapes
// The m slider always shows the drawing's number of vertices. A shape is
// highlighted while the drawing is that shape, however it was drawn (Random:
// while the drawing is the tree it just drew). Moving the slider draws the
// shape last used or recognised at the new size; Undo brings back what was
// there before.
const tiles = [...document.querySelectorAll("[data-shape]")];
const SHAPE_TEXT = {
  chain: "the chain", zigzag: "the zigzag", zigzagDual: "the dual zigzag",
  starMin: "the star", starMax: "the dual star",
  typeD: "type D", typeE: "type E", random: "a random tree",
};
let shape = "chain";          // what the m slider draws
let fresh = null;             // the shape just drawn, until the drawing changes
let drawing = false;          // true while a shape is being drawn
const shapeForms = new Map(); // "name/m" -> canonical form

function has(name, m) {
  const [lo, hi] = sizes(name, maxM);
  return m >= lo && m <= hi;
}

function shapeForm(name, m) {
  const key = `${name}/${m}`;
  if (!shapeForms.has(key)) shapeForms.set(key, Z.orientedTreeForm(SHAPES[name](m), m));
  return shapeForms.get(key);
}

// Draw a shape at m vertices, or at the nearest size the shape has.
function drawShape(name, m) {
  const [lo, hi] = sizes(name, maxM);
  m = clamp(m, lo, hi);
  shape = name;
  fresh = name;
  drawing = true;
  editor.load(m, SHAPES[name](m));
  drawing = false;
}

// Highlight the shapes the drawing is (form: its canonical form, or null),
// and draw the pictures at the slider's m.
function syncShapes(form, m) {
  const is = form ? tiles.map((b) => b.dataset.shape)
    .filter((name) => name !== "random" && has(name, m) && shapeForm(name, m) === form) : [];
  if (fresh === "random") is.push("random");
  if (is.length && !is.includes(shape)) shape = is[0];
  for (const b of tiles) {
    const name = b.dataset.shape, [lo, hi] = sizes(name, maxM);
    const size = clamp(mSlider.value, lo, hi);
    b.setAttribute("aria-pressed", String(is.includes(name)));
    drawGlyph(b.querySelector("svg"), name, size);
    if (name === "typeD" || name === "typeE") tex(b.querySelector("span"), `${name.slice(-1)}_{${size}}`);
  }
  const [lo, hi, why] = sizes(shape, maxM);
  for (let k = 1; k <= maxM; k++) mSlider.mark(k, k >= lo && k <= hi ? "" : why);
  $("#msel").title = `Number of vertices: drag to draw ${SHAPE_TEXT[shape]} with another number`;
}

// ------------------------------------------------------------- the hint
// One line under the canvas saying what a click does now. Every message also
// sits, invisible, in #hint-sizer, in the same place: the line is as tall as
// the longest of them at this width, so nothing below it moves.
// On a touch screen: tap, and press and hold where a mouse would right-click.
const TAP = TOUCH ? "Tap" : "Click", DELETE = TOUCH ? "press and hold to delete" : "right-click to delete";
const DEL = `${DELETE} it`;
const HINTS = {
  empty: "Or start from a shape below.",
  arc: `${TAP} the arrow to reverse it, or ${DEL}.`,
  selected: `${TAP} where the arrow should go, or this vertex again to deselect.`,
  vertex: `${TAP} to select, drag to move, or ${DELETE}.`,
  pieces: (k) => `${k} pieces: draw arrows between them to make one tree.`,
  idle: `${TAP} a vertex to draw arrows from it, or empty space to add one.`,
};
$("#hint-sizer").replaceChildren(...Object.values(HINTS)
  .map((t) => h("span", "", typeof t === "function" ? t(maxM) : t)));

function renderHint(st = editorState) {
  editorState = st;
  let text, warn = false;
  if (!st.vertices) text = HINTS.empty;
  else if (st.hover === "arc") text = HINTS.arc;
  else if (st.selected) text = HINTS.selected;
  else if (st.hover === "vertex") text = HINTS.vertex;
  else if (pieces > 1) { text = HINTS.pieces(pieces); warn = true; }
  else text = HINTS.idle;
  const hint = $("#hint");
  hint.classList.toggle("warn", warn);
  hint.textContent = text;
}

// ----------------------------------------------------------- the editor
const editor = new TreeEditor($("#canvas"), {
  maxVertices: maxM,
  onChange: () => { if (!drawing) fresh = null; update(); },
  onMessage: toast,
  onState: (st) => renderHint(st),
});

// -------------------------------------------------------------- sliders
const nSlider = new Slider($("#nsel"), {
  label: "Rank", valueText: (n) => `rank ${n}`, min: 1, max: 3, value: state.n, onInput: setN,
});
const mSlider = new Slider($("#msel"), {
  label: "Vertices", valueText: vertices, min: 1, max: maxM, value: 4,
  onInput: (m) => drawShape(shape, m),
});

// ------------------------------------------------------------- the link
function writeHash() {
  const { m, arcs } = editor.indexed();
  const a = arcs.map(([x, y]) => `${x}-${y}`).join(",");
  // the address says k=local; inside, the kind is called padic, as in the data
  const k = state.kind === "padic" ? "local" : state.kind;
  const hash = m ? `#m=${m}&a=${a}&n=${state.n}&k=${k}` : "";
  history.replaceState(null, "", hash || location.pathname);
}

function readHash() {
  const p = new URLSearchParams(location.hash.slice(1));
  const m = parseInt(p.get("m"), 10);
  if (p.get("n")) state.n = Math.min(nSlider.max, Math.max(1, parseInt(p.get("n"), 10) || 2));
  const k = p.get("k");                       // k=padic is what older links say
  if (k === "local" || k === "padic") state.kind = "padic";
  else if (k === "topological") state.kind = "topological";
  if (!(m >= 1 && m <= maxM)) return null;
  const pairs = (p.get("a") || "").split(",").filter(Boolean);
  if (pairs.some((s) => !/^\d+-\d+$/.test(s))) return null;
  const arcs = pairs.map((s) => s.split("-").map(Number));
  if (arcs.some(([x, y]) => !(x < m && y < m))) return null;
  // only a forest, as the editor draws: orientedTreeForm never finishes on a
  // cycle, and a repeated arc or a loop is refused here too
  const root = Array.from({ length: m }, (_, i) => i);
  const find = (x) => (root[x] === x ? x : (root[x] = find(root[x])));
  for (const [x, y] of arcs) {
    if (find(x) === find(y)) return null;
    root[find(x)] = find(y);
  }
  return [m, arcs];
}

// ------------------------------------------------------------ the flow
async function update() {
  writeHash();
  syncControls();
  const my = ++ticket;
  const { m, arcs } = editor.indexed();
  pieces = editor.components();
  renderHint();
  if (m) mSlider.set(m);
  const form = m && pieces === 1 ? Z.orientedTreeForm(arcs, m) : null;
  syncShapes(form, m);
  if (!form) {
    current = null;
    problem = !m ? "Draw a tree quiver, or pick a shape, to see its zeta functions."
      : `The quiver has ${pieces} pieces. Join them with arrows to see its zeta functions.`;
    renderIdent();
    showResult();
    return;
  }
  const slow = setTimeout(() => { if (my === ticket) setLoading(true); }, 150);
  let next = null;
  try {
    const idx = (await mIndex(m)).forms.get(form);
    if (idx === undefined) throw new Error("This tree is not in the exported data.");
    next = { m, idx };
  } catch (err) {
    problem = String(err.message || err);
  } finally {
    clearTimeout(slow);
  }
  if (my !== ticket) return;
  if (next && (!current || current.m !== next.m || current.idx !== next.idx)) {
    state.numExpanded = false;
    state.polesExpanded = false;
  }
  current = next;
  renderIdent();
  showResult();
}

// Fetch the function to show (the current tree, kind and rank), then draw it.
let showTicket = 0;
let shown = null;             // {m, idx, kind, n, rec, arcs, err}: what renderResult draws
async function showResult() {
  const my = ++showTicket;
  let rec = null, arcs = null, fac = null, err = "";
  if (current) {
    const slow = setTimeout(() => { if (my === showTicket) setLoading(true); }, 150);
    try {
      rec = await fnRecord(current.m, current.idx, state.kind, state.n);
      arcs = (await mIndex(current.m)).arcs[current.idx];   // for the coincidence residue
      if (rec) fac = await factorInfo(current.m, current.idx, state.kind, state.n, state.numFactored).catch(() => null);
    } catch (e) {
      err = String(e.message || e);
    } finally {
      clearTimeout(slow);
    }
    if (my !== showTicket) return;
    shown = { ...current, kind: state.kind, n: state.n, rec, arcs, fac, err };
    showCode(shown);
  }
  setLoading(false);
  renderResult();
}

// The SageMath code in the About section that recomputes the function in the
// result card with the IdThick package. P_{m,idx} is tree_poset(m, idx) there:
// the package checks its enumeration against the same published labels.
// database=False makes it compute even where a database of precomputed
// functions is installed.
function showCode({ m, idx, kind, n }) {
  const fn = kind === "padic" ? "local_zeta_function" : "topological_zeta_function";
  $("#sage-code").textContent =
    `import idthick as it\nP = it.tree_poset(${m}, ${idx})\nit.${fn}(P, ${n}, database=False)`;
  showTime({ m, idx, kind, n });
}

// Under the code: how long the function took to compute when the database was
// built, read from data/m<m>/time.json (fetched once per m, when first needed).
// An entry is seconds (one thread, on index.machines[0]) or [seconds, threads,
// machine]; with no entry, or no file, the line is hidden.
const timeFiles = new Map();
let timeTicket = 0;
async function showTime({ m, idx, kind, n }) {
  const my = ++timeTicket;
  const line = $("#sage-time");
  if (!timeFiles.has(m)) timeFiles.set(m, getJSON(`data/m${m}/time.json`).catch(() => null));
  const file = await timeFiles.get(m);
  if (my !== timeTicket) return;
  const kinds = (index && index.kinds) || ["padic", "topological"];
  const e = file?.time?.[idx]?.[kinds.indexOf(kind)]?.[n - 1];
  const machine = index?.machines?.[Array.isArray(e) ? e[2] : 0];
  if (e == null || !machine) { line.hidden = true; return; }
  const [secs, threads] = Array.isArray(e) ? e : [e, 1];
  line.textContent = `This took ${duration(secs)} using `
    + `${threads === 1 ? "one thread" : `${threads} threads`} on ${machine}.`;
  line.hidden = false;
}

// 0.00224 -> "2.2 ms", 3.49 -> "3.5 s", 314 -> "5 min 14 s" (two significant
// figures below a minute, so 0.999 is "1 s", not "1000 ms")
function duration(s) {
  const ms = +(s * 1000).toPrecision(2);
  if (ms < 1000) return `${ms} ms`;
  const sec = +s.toPrecision(2);
  if (sec < 60) return `${sec} s`;
  const t = Math.round(s), min = Math.floor(t / 60), rest = t % 60;
  return rest ? `${min} min ${rest} s` : `${min} min`;
}

function setLoading(on) {
  const r = $("#result");
  r.classList.toggle("loading", on);
  r.setAttribute("aria-busy", String(on));
}

function syncControls() {
  const m = editor.vertices.length;
  for (const b of document.querySelectorAll("#kind button")) {
    b.setAttribute("aria-pressed", String(b.dataset.kind === state.kind));
  }
  $(".result-card").dataset.kind = state.kind;       // for styling by kind (both kinds are teal now)
  nSlider.set(state.n);
  for (let n = 1; n <= nSlider.max; n++) {
    const have = index && m ? (index.coverage[state.kind][m] || {})[n] || 0 : 0;
    const complete = index && m ? have === index.trees[m] : true;
    nSlider.mark(n, complete ? "" : "not computed for trees of this size");
  }
}

function setN(n) {
  state.n = n;
  writeHash(); syncControls(); showResult();
}

// ------------------------------------------------- which tree, and moving on
function renderIdent() {
  const name = $("#ident-name");
  if (current) tex(name, `\\mathsf{Q} = \\mathsf{Q}(P_{${current.m},${current.idx}})`);
  else name.replaceChildren();
  const last = index ? index.trees[lastM()] - 1 : 0;
  $("#prev").disabled = !current || (current.m === 1 && current.idx === 0);
  $("#next").disabled = !current || !index || (current.m === lastM() && current.idx === last);
}

// The tree before or after the current one: idx within m, then on to the
// next or previous m.
function step(d) {
  if (!current || !index) return;
  let { m, idx } = current;
  idx += d;
  if (idx < 0) {
    if (m <= 1) return;
    m -= 1;
    idx = index.trees[m] - 1;
  } else if (idx >= index.trees[m]) {
    if (m >= lastM()) return;
    m += 1;
    idx = 0;
  }
  goTo(m, idx);
}

async function goTo(m, idx) {
  try {
    editor.load(m, (await mIndex(m)).arcs[idx]);
  } catch (err) {
    toast(String(err.message || err));
  }
}

// "8, 121", "8 121", "P_{8,121}": any two numbers
function goToTyped() {
  const input = $("#goto");
  const g = input.value.match(/(\d+)\D+(\d+)/);
  const m = g ? +g[1] : NaN, idx = g ? +g[2] : NaN;
  if (!index) return;
  if (!(m >= 1 && m <= lastM())) {
    toast(`Type the number of vertices (1 to ${lastM()}) and the index, e.g. 8, 121`);
    return;
  }
  if (!(idx >= 0 && idx < index.trees[m])) {
    const n = index.trees[m];
    toast(`There ${n === 1 ? "is 1 tree" : `are ${fmt(n)} trees`} with ${vertices(m)}: the index goes from 0 to ${fmt(n - 1)}`);
    return;
  }
  input.value = "";
  input.blur();
  goTo(m, idx);
}

// -------------------------------------------------------------- results
let lastCandidate = false;    // the last render tried a single fraction

function renderResult() {
  const box = $("#result");
  lastCandidate = false;
  if (!current) {
    box.replaceChildren(h("p", "empty", problem));
    return;
  }
  const { m, idx } = current;
  // what was fetched for this tree, kind and rank; if it is not in yet, the
  // showResult on its way draws it
  if (!shown || shown.m !== m || shown.idx !== idx || shown.kind !== state.kind || shown.n !== state.n) return;
  const rec = shown.rec;
  if (!rec) {
    box.replaceChildren(shown.err ? h("p", "empty", shown.err)
      : prose(h("p", "empty"), `Not stored: ${state.kind === "padic" ? "local" : "topological"}, rank ${state.n}, for trees with ${m} vertices.`));
    return;
  }
  const padic = state.kind === "padic";
  // what is shown: for p-adic functions the binomial form, else the stored pair
  const S = padic ? padicShown(rec) : { num: rec.num, sign: 1n, terms: rec.terms, deg: rec.deg };
  const nfac = padic ? S.model.factors.length : rec.den.lin.length;
  const P = "\\mathsf{Q}";                    // the quiver, named in the header as Q(P_{m,idx})
  const zeta = padic ? `\\zeta_{${P},\\,${state.n},\\,\\mathfrak{o}}`
    : `\\mathrm{Z}_{${P},\\,${state.n}}`;                    // no o: it does not depend on it
  const lhs = `${zeta}(s)`;
  // a local function is always zeta(s) = N(q, q^{-s}) / D(q, q^{-s}) followed
  // by N(q, t) and D(q, t); a short topological one is one fraction
  if (!padic && S.terms <= FRACTION_TERMS && nfac <= FRACTION_FACTORS) {
    lastCandidate = true;
    box.replaceChildren(...fractionView(rec, S, lhs, padic), ...factsView(rec, S, padic, zeta, shown));
    const f = box.querySelector(".fraction");
    if (f.scrollWidth <= f.clientWidth + 1) return;       // it fits
  }
  box.replaceChildren(...splitView(rec, S, lhs, padic), ...factsView(rec, S, padic, zeta, shown));
}

const termsText = (k) => `${fmt(k)} term${k === 1 ? "" : "s"}`;

// Z = N / D as one fraction, for the short ones. The copy buttons wrap below
// it when they do not fit beside it, so it is as wide as before when it fits.
function fractionView(rec, S, lhs, padic) {
  const N = padic ? Z.padicNumeratorTeX(S.num, S.sign) : Z.topNumeratorTeX(rec.num);
  const D = padic ? Z.padicDenominatorTeX(S.model) : Z.topDenominatorTeX(rec.den);
  const head = h("div", "res-head");
  head.append(tex(h("div", "fraction math-display"), `${lhs} = \\dfrac{${N}}{${D}}`, { display: true }),
    copyActions(rec, S, padic));
  return [head];
}

// The numerator and denominator one after the other, for the long ones.
function splitView(rec, S, lhs, padic) {
  const out = [];
  const fac = shown.fac;                       // {status, list} (factorInfo), or null
  const factored = state.numFactored && fac?.status === 2 && fac.list ? fac.list : null;
  const head = h("div", "res-head");
  tex(head.appendChild(h("div", "res-title")),
    `${lhs} = ${padic ? "\\dfrac{N(q,\\,q^{-s})}{D(q,\\,q^{-s})}" : "\\dfrac{N(s)}{D(s)}"}`, { display: true });
  head.appendChild(copyActions(rec, S, padic, factored));
  out.push(head);

  // denominator
  const denBlock = h("div", "block");
  const denLab = denBlock.appendChild(h("div", "block-label"));
  denLab.append(h("span", "", "Denominator"), prose(h("span", "sub"), padic
    ? `degree ${S.deg[2]} in $q$, ${S.deg[3]} in $t$`
    : `degree ${S.deg[3]}`));
  // set inline, where \allowbreak lets the product wrap on narrow screens
  const sep = "\\allowbreak ";
  const denMath = denBlock.appendChild(h("div", "math-flow"));
  const Dn = padic ? "D(q,t)" : "D(s)", Nn = padic ? "N(q,t)" : "N(s)";
  tex(denMath, `${Dn} = ${padic ? Z.padicDenominatorTeX(S.model, sep) : Z.topDenominatorTeX(rec.den, sep)}`);

  // numerator
  const numBlock = h("div", "block");
  const numLab = numBlock.appendChild(h("div", "block-label"));
  numLab.append(h("span", "", "Numerator"),
    h("span", "sub", termsText(S.terms) + (fac?.status === 1 ? " \u00B7 irreducible" : "")));
  const toggles = numLab.appendChild(h("span", "toggles"));
  if (fac?.status === 2) {
    // fetching the factors, the first time, goes through showResult
    const fb = toggles.appendChild(h("button", "link toggle", factored ? "Expand" : "Factorize"));
    fb.setAttribute("aria-pressed", String(!!factored));
    fb.addEventListener("click", () => {
      state.numFactored = !factored;
      if (factored) renderResult(); else showResult();
    });
  }
  const ends = Z.numeratorEnds(S, state.kind, S.sign, COMPACT_TERMS);
  if (!ends.all && !factored) {
    const toggle = toggles.appendChild(h("button", "link toggle",
      state.numExpanded ? "Show fewer terms" : `Show all ${fmt(S.terms)} terms`));
    toggle.setAttribute("aria-expanded", String(state.numExpanded));
    toggle.addEventListener("click", () => { state.numExpanded = !state.numExpanded; renderResult(); });
  }
  if (factored) {
    // a factor of many terms is shortened, as the numerator is
    tex(numBlock.appendChild(h("div", "math-flow")),
      `${Nn} = ${Z.factoredTeX(factored, state.kind, COMPACT_TERMS, "\\allowbreak ")}`);
  } else if (!ends.all && !state.numExpanded) {
    tex(numBlock.appendChild(h("div", "math-flow")), `${Nn} = ${Z.endsTeX(ends)}`);
  } else if (!padic) {
    tex(numBlock.appendChild(h("div", "math-flow")), `${Nn} = ${Z.topNumeratorTeX(rec.num)}`);
  } else if (S.terms <= FULL_LIMIT) {
    tex(numBlock.appendChild(h("div", "math-flow")), `${Nn} = ${Z.padicNumeratorTeX(S.num, S.sign)}`);
  } else {
    numBlock.appendChild(prose(h("p", "note"), "Grouped by powers of $t$."));
    numBlock.appendChild(numeratorRows(S.num, S.sign));
  }
  out.push(numBlock, denBlock);          // as in N / D: the numerator on top
  return out;
}

// Poles, the functional equation, and the coincidence residue. `at` is what is
// shown: its m, n and arcs.
function factsView(rec, S, padic, zeta, at) {
  const facts = h("div", "facts");
  const poles = facts.appendChild(h("div", "fact"));
  const lab = poles.appendChild(h("div", "fact-label"));
  const title = lab.appendChild(h("span", "", "Real poles and their orders"));   // wraps as one piece
  if (rec.poles.length > POLE_LIMIT) title.appendChild(h("span", "sub", ` · ${rec.poles.length} in all`));
  if (rec.poles.length) {
    lab.classList.add("with-toggle");
    const vis = lab.appendChild(h("button", "link toggle", state.polesVisual ? "Show as a list" : "Visualize"));
    vis.setAttribute("aria-pressed", String(state.polesVisual));
    vis.addEventListener("click", () => { state.polesVisual = !state.polesVisual; renderResult(); });
    if (state.polesVisual) {
      poles.appendChild(poleLine(rec.poles, state.n));
      return factsRest(facts, rec, padic, zeta, at);
    }
  }
  const chips = poles.appendChild(h("div", "chips"));
  const shown = state.polesExpanded ? rec.poles : rec.poles.slice(0, POLE_LIMIT);
  for (const [a, b, o] of shown) {
    const c = chips.appendChild(h("span", "chip"));
    tex(c.appendChild(h("span")), `s = ${Z.fracTeX(a, b)}`);
    c.appendChild(h("span", "ord", `order ${o}`));
  }
  if (rec.poles.length > POLE_LIMIT) {
    const more = chips.appendChild(h("button", "link chip-more",
      state.polesExpanded ? "Show fewer" : `+ ${rec.poles.length - POLE_LIMIT} more`));
    more.setAttribute("aria-expanded", String(state.polesExpanded));
    more.addEventListener("click", () => { state.polesExpanded = !state.polesExpanded; renderResult(); });
  }
  if (!rec.poles.length) chips.appendChild(h("span", "muted", "none"));
  return factsRest(facts, rec, padic, zeta, at);
}

// The facts after the poles: the functional equation and the coincidence residue.
function factsRest(facts, rec, padic, zeta, at) {
  if (padic) {
    const fe = facts.appendChild(h("div", "fact"));
    fe.appendChild(h("div", "fact-label", "Functional equation"));
    const src = Z.functionalEquationTeX(rec.fe, zeta);
    if (src) tex(fe.appendChild(h("div")), src);
    else fe.appendChild(prose(h("div", "muted"), "none of the form $\\pm q^{a - bs}$"));
  }
  // The coincidence residue: lim_{t -> 1} (1 - t)^{mn} N(1, t) / D(1, t), or
  // lim_{s -> 0} s^{-mn} Z(1/s). Both are (e(P)/m!)^n, which is how it is
  // computed here (tests/test_values.mjs checks it against every stored
  // function). q is set to 1 before the limit: the limit in (q, t) jointly
  // need not exist.
  if (at && at.arcs) {
    const { m, n, arcs } = at;
    const c = Z.coincidence(arcs, m, n);
    const limit = padic
      ? `\\lim\\limits_{t \\to 1}\\,(1-t)^{${m * n}}\\,\\dfrac{N(1,t)}{D(1,t)}`
      : `\\lim\\limits_{s \\to 0}\\,s^{-${m * n}}\\,${zeta}(s^{-1})`;
    const value = c.den === 1n ? `${c.num}` : `\\dfrac{${c.num}}{${c.den}}`;
    const co = facts.appendChild(h("div", "fact"));
    co.appendChild(h("div", "fact-label", "Coincidence residue"));
    // display mode, like Z = N / D: an inline \lim with a \dfrac overflows its line by a pixel,
    // which gave the box a vertical scroll bar
    tex(co.appendChild(h("div", "math-display")), `${limit} = ${value}`, { display: true });
  }
  return [facts];
}

// The real poles on the number line from 0 to n - 1, where every real pole lies
// (for rank 1 the line runs to 1). Each pole is a dot on the line whose area
// grows with its order; hovering over it names the pole and its order. Only the
// integers are written under the line, with tick marks at the quarters.
const SVGNS = "http://www.w3.org/2000/svg";

function poleLine(poles, n) {
  const hi = Math.max(1, n - 1);
  const radius = (o) => 2.5 * Math.sqrt(o);              // area proportional to the order
  // The same for every function, with room above the line for a dot of order 10 (the
  // highest stored); the height is in the CSS, shared with the list (.pole-line, .chips).
  const base = 10, labelTop = 17;
  const wrap = h("div", "pole-line");
  const svg = wrap.appendChild(document.createElementNS(SVGNS, "svg"));
  const el = (parent, tag, attrs) => {
    const e = parent.appendChild(document.createElementNS(SVGNS, tag));
    for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
    return e;
  };
  const name = (a, b) => (b === 1 ? `${a}` : `${a}/${b}`);
  svg.setAttribute("role", "img");
  svg.setAttribute("aria-label", `The real poles on the number line from 0 to ${hi}: `
    + poles.map(([a, b, o]) => `s = ${name(a, b)} of order ${o}`).join(", "));
  const pct = (v) => `${(100 * v) / hi}%`;
  el(svg, "line", { class: "pl-axis", x1: "0%", x2: "100%", y1: base, y2: base });
  for (let k = 0; k <= 4 * hi; k++) {
    const whole = k % 4 === 0;
    el(svg, "line", { class: whole ? "pl-tick" : "pl-tick pl-minor", x1: pct(k / 4), x2: pct(k / 4), y1: base, y2: base + (whole ? 8 : 6) });
    if (whole) {
      const s = wrap.appendChild(h("span", "pl-label"));
      s.style.left = pct(k / 4);
      s.style.top = `${labelTop}px`;
      tex(s, `${k / 4}`);
    }
  }
  // the biggest first, so that smaller dots are drawn on top of them
  for (const [a, b, o] of [...poles].sort((p, q) => q[2] - p[2])) {
    const x = pct(a / b), r = radius(o);
    const g = el(svg, "g", { class: "pl-pole" });
    el(g, "title", {}).textContent = `s = ${name(a, b)}, order ${o}`;
    el(g, "circle", { class: "pl-hit", cx: x, cy: base, r: r + 4 });
    el(g, "circle", { class: "pl-disc", cx: x, cy: base, r });
  }
  return wrap;
}

// Copy, beside Z = N / D: one quiet button and its menu, SageMath (the function
// as Sage code), LaTeX (N / D as shown) and Link (the address, whose #... holds
// the tree, kind and rank, so it opens this view). The menu closes on a choice,
// a click elsewhere or Escape; the arrow keys move through it.
let openCopy = null;                       // {wrap, close} of the open menu
document.addEventListener("click", (e) => { if (openCopy && !openCopy.wrap.contains(e.target)) openCopy.close(); });
document.addEventListener("keydown", (e) => { if (e.key === "Escape" && openCopy) openCopy.close(true); });

function svgIcon(cls, shapes) {
  const svg = document.createElementNS(SVGNS, "svg");
  svg.setAttribute("viewBox", "0 0 24 24");
  svg.setAttribute("aria-hidden", "true");
  if (cls) svg.setAttribute("class", cls);
  for (const [tag, attrs] of shapes) {
    const e = svg.appendChild(document.createElementNS(SVGNS, tag));
    for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  }
  return svg;
}

function copyActions(rec, S, padic, factored = null) {
  const wrap = h("div", "actions copy-menu");
  const btn = wrap.appendChild(h("button", "copy-btn"));
  btn.type = "button";
  btn.setAttribute("aria-haspopup", "menu");
  btn.setAttribute("aria-expanded", "false");
  btn.append(svgIcon("", [["rect", { x: 9, y: 9, width: 11, height: 11, rx: 2 }], ["path", { d: "M5 15V5a2 2 0 0 1 2-2h8" }]]),
    "Copy", svgIcon("chev", [["path", { d: "M6 9l6 6 6-6" }]]));
  const list = wrap.appendChild(h("ul", "copy-list"));
  list.setAttribute("role", "menu");
  list.hidden = true;
  const choices = [
    ["SageMath", "", () => {
      const code = padic ? Z.padicSage(S) : Z.topSage(rec);
      copy(code, `Sage code copied (${fmt(code.length)} characters)`);
    }],
    ["LaTeX", "", () => {
      const N = factored ? Z.factoredTeX(factored, padic ? "padic" : "topological")
        : padic ? Z.padicNumeratorTeX(S.num, S.sign) : Z.topNumeratorTeX(rec.num);
      const D = padic ? Z.padicDenominatorTeX(S.model) : Z.topDenominatorTeX(rec.den);
      const code = `\\frac{${N}}{${D}}`;
      copy(code, `LaTeX copied (${fmt(code.length)} characters)`);
    }],
    ["Link", "A link that opens this tree, kind and rank", () => copy(location.href, "Link to this view copied")],
  ];
  const close = (refocus = false) => {
    list.hidden = true;
    btn.setAttribute("aria-expanded", "false");
    if (openCopy && openCopy.wrap === wrap) openCopy = null;
    if (refocus) btn.focus();
  };
  const items = choices.map(([label, title, act]) => {
    const li = list.appendChild(h("li"));
    li.setAttribute("role", "none");
    const b = li.appendChild(h("button", "", label));
    b.type = "button";
    b.tabIndex = -1;
    b.setAttribute("role", "menuitem");
    if (title) b.title = title;
    b.addEventListener("click", () => { close(true); act(); });
    return b;
  });
  const open = () => {
    if (openCopy) openCopy.close();
    list.hidden = false;
    btn.setAttribute("aria-expanded", "true");
    openCopy = { wrap, close };
    items[0].focus();
  };
  btn.addEventListener("click", () => (list.hidden ? open() : close()));
  btn.addEventListener("keydown", (e) => {
    if ((e.key === "ArrowDown" || e.key === "ArrowUp") && list.hidden) { e.preventDefault(); open(); }
  });
  list.addEventListener("keydown", (e) => {
    const i = items.indexOf(document.activeElement);
    const go = { ArrowDown: i + 1, ArrowUp: i - 1 + items.length, Home: 0, End: items.length - 1 }[e.key];
    if (go !== undefined) { e.preventDefault(); items[go % items.length].focus(); }
    else if (e.key === "Tab") close();
  });
  return wrap;
}

// The binomial form of a p-adic record, worked out once: for 298 functions it
// multiplies the numerator by a few cyclotomic factors (see zeta.js).
const shownCache = new WeakMap();
function padicShown(rec) {
  let S = shownCache.get(rec);
  if (!S) shownCache.set(rec, (S = Z.padicShown(rec)));
  return S;
}

function numeratorRows(num, sign) {
  const wrap = h("div", "rows");
  const observer = new IntersectionObserver((entries) => {
    for (const e of entries) {
      if (!e.isIntersecting) continue;
      observer.unobserve(e.target);
      drawRow(e.target, ROW_LIMIT);
    }
  }, { root: null, rootMargin: "400px 0px" });
  for (const row of num) {
    const r = wrap.appendChild(h("div", "nrow pending"));
    r._row = row;
    tex(r.appendChild(h("div", "lab")), `t^{${row[0]}}`);
    r.appendChild(h("div", "poly"));
    observer.observe(r);
  }
  function drawRow(r, limit) {
    const [j, lo, cs] = r._row;
    const nz = cs.reduce((s, c) => s + (Z.big(c) !== 0n ? 1 : 0), 0);
    const poly = r.querySelector(".poly");
    tex(poly, Z.polyTeX(lo, cs, "q", sign, "", limit) + (nz > limit ? "\\;+\\;\\cdots" : ""), { html: true });
    if (nz > limit) {
      const more = r.appendChild(h("button", "link", `show all ${fmt(nz)} terms`));
      more.addEventListener("click", () => { more.remove(); drawRow(r, Infinity); });
    }
    r.classList.remove("pending");
  }
  return wrap;
}

// A fraction that fitted may not fit any more (or the other way round) when
// the card changes width.
let lastWidth = 0, resizeTimer = null;
new ResizeObserver(([entry]) => {
  const w = Math.round(entry.contentRect.width);
  if (w === lastWidth) return;
  lastWidth = w;
  if (!lastCandidate) return;
  clearTimeout(resizeTimer);
  resizeTimer = setTimeout(renderResult, 120);
}).observe($("#result"));

// ------------------------------------------------------------- controls
function bindControls() {
  for (const b of document.querySelectorAll("#kind button")) {
    b.addEventListener("click", () => { state.kind = b.dataset.kind; writeHash(); syncControls(); showResult(); });
  }
  $("[data-act=tidy]").addEventListener("click", () => editor.tidy());
  $("[data-act=dual]").addEventListener("click", () => editor.dual());
  $("[data-act=undo]").addEventListener("click", () => editor.undo());
  $("[data-act=clear]").addEventListener("click", () => editor.clear());
  for (const b of tiles) b.addEventListener("click", () => drawShape(b.dataset.shape, mSlider.value));
  $("#prev").addEventListener("click", () => step(-1));
  $("#next").addEventListener("click", () => step(1));
  $("#goto").addEventListener("keydown", (e) => { if (e.key === "Enter") goToTyped(); });
  $("#copy-code").addEventListener("click", () => copy($("#sage-code").textContent, "SageMath code copied"));
  // the address bar's #... holds the tree, so this scrolls rather than following the link
  $("#to-about").addEventListener("click", (e) => { e.preventDefault(); showAbout(true); });
}

function showAbout(animate) {
  const still = matchMedia("(prefers-reduced-motion: reduce)").matches;
  $("#about").scrollIntoView({ behavior: animate && !still ? "smooth" : "auto" });
  $("#about-title").focus({ preventScroll: true });
}

async function start() {
  const toAbout = location.hash === "#about";      // a link to the About section (the tree's hash replaces it)
  bindControls();
  try {
    index = await getJSON("data/index.json");
  } catch (err) {
    toast("Could not load data/index.json — run build/export.py first");
  }
  if (index) {
    maxM = index.max_m;
    editor.max = maxM;
    mSlider.setRange(1, maxM);
    if (index.max_n >= 1) nSlider.setRange(1, index.max_n);
  }
  state.n = Math.min(state.n, nSlider.max);
  await katexReady;
  if (window.renderMathInElement) {
    window.renderMathInElement(document.body, { delimiters: MATH_DELIMITERS, throwOnError: false });
  }
  const fromHash = readHash();
  const [m, arcs] = fromHash || [4, SHAPES.typeD(4)];
  mSlider.set(m);
  editor.load(m, arcs, { record: false });
  if (toAbout) showAbout(false);
}

start();
