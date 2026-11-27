// The Shape buttons: families of tree quivers, one for each number m of
// vertices in SIZES, and a small picture of each (its Hasse diagram, drawn
// with hasseLayout like the editor's Tidy, so arrows point up).
//
// The Dynkin types D and E are equioriented: every arrow points towards the
// end of the long arm, the only sink (D_4 is P_{4,5}).
import { hasseLayout } from "./editor.js";

const upTo = (m) => [...Array(Math.max(0, m - 1)).keys()];   // 0, 1, ..., m - 2

// arcs [a, b] (an arrow a -> b) on the vertices 0, ..., m - 1
export const SHAPES = {
  chain: (m) => upTo(m).map((i) => [i, i + 1]),
  zigzag: (m) => upTo(m).map((i) => (i % 2 ? [i + 1, i] : [i, i + 1])),
  // every arrow of the zigzag reversed: a different tree only for odd m
  zigzagDual: (m) => upTo(m).map((i) => (i % 2 ? [i, i + 1] : [i + 1, i])),
  starMin: (m) => upTo(m).map((i) => [0, i + 1]),
  starMax: (m) => upTo(m).map((i) => [i, m - 1]),
  // the chain 1 -> 2 -> ... -> m-1 through the branch vertex 2, and 0 -> 2
  typeD: (m) => [[0, 2], ...upTo(m).filter((i) => i >= 1).map((i) => [i, i + 1])],
  // the chain 0 -> 1 -> ... -> m-2 through the branch vertex 2, and m-1 -> 2
  typeE: (m) => [...upTo(m - 1).map((i) => [i, i + 1]), [m - 1, 2]],
  random: (m) => upTo(m).map((i) => {
    const p = Math.floor(Math.random() * (i + 1));     // an earlier vertex
    return Math.random() < 0.5 ? [p, i + 1] : [i + 1, p];
  }),
};

// [smallest m, largest m, why no other] for the shapes that do not exist
// for every m
const SIZES = { typeD: [4, Infinity, "D needs at least 4 vertices"], typeE: [6, 8, "E needs 6, 7 or 8 vertices"] };
export const sizes = (name, maxM) => {
  const [lo, hi, why] = SIZES[name] || [1, maxM, ""];
  return [lo, Math.min(hi, maxM), why];
};

// Draw the shape `name` on m vertices into the empty <svg> `svg`, which is
// w x h pixels. Random has a die instead.
const NS = "http://www.w3.org/2000/svg";
function el(tag, attrs, parent) {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  parent.appendChild(e);
  return e;
}

export function drawGlyph(svg, name, m, w = 44, h = 34) {
  svg.replaceChildren();
  svg.setAttribute("viewBox", `0 0 ${w} ${h}`);
  svg.setAttribute("aria-hidden", "true");
  if (name === "random") {
    const s = Math.min(w, h) - 10, x0 = (w - s) / 2, y0 = (h - s) / 2;
    el("rect", { x: x0, y: y0, width: s, height: s, rx: 4, class: "glyph-die" }, svg);
    for (const [fx, fy] of [[0.25, 0.25], [0.5, 0.5], [0.75, 0.75], [0.75, 0.25], [0.25, 0.75]]) {
      el("circle", { cx: x0 + fx * s, cy: y0 + fy * s, r: 1.9, class: "glyph-dot" }, svg);
    }
    return;
  }
  const ids = [...Array(m).keys()];
  const arcs = SHAPES[name](m);
  const { level, maxLevel, x } = hasseLayout(ids, arcs);
  const xs = ids.map((u) => x.get(u));
  const lo = Math.min(...xs), hi = Math.max(...xs);
  const pad = 4;
  const sx = hi > lo ? Math.min(9, (w - 2 * pad) / (hi - lo)) : 0;
  const sy = maxLevel ? Math.min(9, (h - 2 * pad) / maxLevel) : 0;
  const r = Math.max(1.3, Math.min(2.4, 0.36 * Math.min(sx || 9, sy || 9)));
  const at = (u) => [w / 2 + (x.get(u) - (lo + hi) / 2) * sx, h / 2 + (maxLevel / 2 - level.get(u)) * sy];
  for (const [a, b] of arcs) {
    const [x1, y1] = at(a), [x2, y2] = at(b);
    el("line", { x1, y1, x2, y2, class: "glyph-line" }, svg);
  }
  for (const u of ids) {
    const [cx, cy] = at(u);
    el("circle", { cx, cy, r, class: "glyph-dot" }, svg);
  }
}
