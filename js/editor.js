// An SVG editor for tree quivers (forests while drawing), and the Hasse-style
// layout it uses, which the shape pictures (shapes.js) share.
//
//   click empty space     add a vertex; with a vertex selected, also an arrow
//                         from it to the new one (so clicking along draws a path)
//   click a vertex        select it; with another selected, add an arrow to it,
//                         unless the two are already joined
//   click an arrow        reverse it
//   drag a vertex         move it
//   right-click           delete a vertex or an arrow (Delete/Backspace: selected vertex);
//                         on a touch screen, press and hold (HOLD_MS) does the same
//   Esc                   deselect;   Cmd/Ctrl-Z: undo
//
// An arrow a -> b means a < b in the poset. Arrows that would close a cycle are
// refused, so the drawing is always a forest. onState({ vertices, selected,
// hover }) reports what the reader can do next, whenever that changes.

const NS = "http://www.w3.org/2000/svg";
const R = 12;                       // vertex radius (viewBox units)
const HEAD = 11, HALF = 5.5;        // arrowhead: length, and half its width
const HOLD_MS = 500;                // a touch held this long, still, is a right-click
export const TOUCH = typeof matchMedia === "function"                 // a touch screen, no mouse
  && matchMedia("(hover: none) and (pointer: coarse)").matches;
const W = 640, H = 400, PAD = 34;

function el(tag, attrs = {}, parent = null) {
  const e = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  if (parent) parent.appendChild(e);
  return e;
}

// ----------------------------------------------------------------- layout
// A Hasse-style layout in which every arrow goes up exactly one level: in a
// forest each vertex can take its level from a neighbour already placed, one
// above or below it, without ever meeting a conflict. Within a level, vertices
// are ordered by the barycentre of their neighbours, pieces side by side.
// Returns levels (0 at the bottom) and x positions in units of the smallest
// gap; xOf gives each vertex's current x, to keep the reader's left-to-right
// order.
export function hasseLayout(ids, arcs, xOf = new Map(ids.map((u, i) => [u, i]))) {
  const up = new Map(ids.map((i) => [i, []])), down = new Map(ids.map((i) => [i, []]));
  for (const [a, b] of arcs) { up.get(a).push(b); down.get(b).push(a); }
  const level = new Map(), comp = new Map();
  let pieces = 0;
  for (const s of ids) {
    if (level.has(s)) continue;
    level.set(s, 0);
    comp.set(s, pieces);
    const piece = [s], stack = [s];
    while (stack.length) {
      const u = stack.pop();
      for (const [ws, step] of [[up.get(u), 1], [down.get(u), -1]]) {
        for (const w of ws) {
          if (level.has(w)) continue;
          level.set(w, level.get(u) + step);
          comp.set(w, pieces);
          piece.push(w);
          stack.push(w);
        }
      }
    }
    const lowest = Math.min(...piece.map((u) => level.get(u)));   // each piece starts at level 0
    for (const u of piece) level.set(u, level.get(u) - lowest);
    pieces++;
  }
  const maxLevel = Math.max(...level.values());
  const nbrs = (u) => up.get(u).concat(down.get(u));
  const x = new Map(xOf);
  const levels = [];
  for (let r = 0; r <= maxLevel; r++) levels.push(ids.filter((u) => level.get(u) === r));
  for (const L of levels) {
    L.sort((a, b) => comp.get(a) - comp.get(b) || x.get(a) - x.get(b));
    L.forEach((u, i) => x.set(u, i - (L.length - 1) / 2));
  }
  // Sweeps: each level is sorted by where its vertices want to be (the median
  // x of their neighbours), then placed by priority (Sugiyama's priority
  // method): vertices with more neighbours first, then from the middle of the
  // level outwards, each as near its wish as those already placed allow, with
  // at least one unit between neighbours in the level. So a chain through a
  // level stays straight and a leaf beside it moves aside. Two of the same
  // standing, equally far from the middle (the two leaves of a fork), are
  // placed together, evenly either side of their wishes.
  const median = (vs, fallback) => {
    if (!vs.length) return fallback;
    const v = [...vs].sort((a, b) => a - b), k = v.length >> 1;
    return v.length % 2 ? v[k] : (v[k - 1] + v[k]) / 2;
  };
  const place = (L) => {
    const want = new Map(L.map((u) => [u, median(nbrs(u).map((w) => x.get(w)), x.get(u))]));
    L.sort((a, b) => comp.get(a) - comp.get(b) || want.get(a) - want.get(b));
    const n = L.length, mid = (n - 1) / 2, deg = (i) => nbrs(L[i]).length;
    const pos = new Array(n).fill(null);
    const bounds = (i) => {                  // room left by those already placed
      let lo = -Infinity, hi = Infinity;
      pos.forEach((p, k) => {
        if (p === null || k === i) return;
        if (k < i) lo = Math.max(lo, p + (i - k));
        else hi = Math.min(hi, p - (k - i));
      });
      return [lo, hi];
    };
    const fit = (i, v) => { const [lo, hi] = bounds(i); return Math.min(hi, Math.max(lo, v)); };
    const order = [...L.keys()].sort((i, j) => deg(j) - deg(i) || Math.abs(i - mid) - Math.abs(j - mid) || i - j);
    for (let t = 0; t < n; t++) {
      const i = order[t], j = order[t + 1];
      if (j !== undefined && deg(i) === deg(j) && Math.abs(i - mid) === Math.abs(j - mid)) {
        const [a, b] = i < j ? [i, j] : [j, i];
        const c = (want.get(L[a]) + want.get(L[b])) / 2, half = (b - a) / 2;
        pos[a] = fit(a, Math.min(want.get(L[a]), c - half));
        pos[b] = fit(b, Math.max(want.get(L[b]), c + half));
        t++;
      } else {
        pos[i] = fit(i, want.get(L[i]));
      }
    }
    L.forEach((u, i) => x.set(u, pos[i]));
  };
  for (let it = 0; it < 40; it++) {         // enough for chains to settle straight
    const sweep = it % 2 ? levels.slice().reverse() : levels;
    for (const L of sweep) place(L);
  }
  return { level, maxLevel, x };
}

// ----------------------------------------------------------------- editor
export class TreeEditor {
  constructor(svg, { maxVertices = 8, onChange = () => {}, onMessage = () => {}, onState = () => {} } = {}) {
    this.svg = svg;
    this.max = maxVertices;
    this.onChange = onChange;
    this.onMessage = onMessage;
    this.onState = onState;
    this.vertices = [];             // {id, x, y}
    this.arcs = [];                 // [fromId, toId]
    this.selected = null;
    this.hover = null;              // "vertex" or "arc" under the pointer
    this._lastState = "";
    this.nextId = 0;
    this.history = [];
    this.anim = null;

    svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
    this.gArcs = el("g", {}, svg);
    this.gVerts = el("g", {}, svg);
    this.hint = el("text", { x: W / 2, y: H / 2, class: "canvas-hint", "text-anchor": "middle" }, svg);
    this.hint.textContent = `${TOUCH ? "Tap" : "Click"} anywhere to place a vertex`;
    // keep the hint at 15 screen pixels, however large the drawing is shown
    new ResizeObserver(([entry]) => {
      const scale = entry.contentRect.width / W;
      if (scale) this.hint.style.fontSize = `${15 / scale}px`;
    }).observe(svg);

    this._bind();
    this.render();
  }

  // ---------------------------------------------------------------- model
  graph() {
    return { vertices: this.vertices.map((v) => ({ ...v })), arcs: this.arcs.map((a) => [...a]) };
  }

  // Positions 0..m-1 in vertex order, and arcs in those positions.
  indexed() {
    const pos = new Map(this.vertices.map((v, i) => [v.id, i]));
    return { m: this.vertices.length, arcs: this.arcs.map(([a, b]) => [pos.get(a), pos.get(b)]) };
  }

  components() {
    const parent = new Map(this.vertices.map((v) => [v.id, v.id]));
    const find = (x) => (parent.get(x) === x ? x : (parent.set(x, find(parent.get(x))), parent.get(x)));
    for (const [a, b] of this.arcs) parent.set(find(a), find(b));
    return new Set(this.vertices.map((v) => find(v.id))).size;
  }

  _snapshot() {
    this.history.push(JSON.stringify({ v: this.vertices, a: this.arcs, n: this.nextId }));
    if (this.history.length > 200) this.history.shift();
  }

  undo() {
    const s = this.history.pop();
    if (!s) return;
    const { v, a, n } = JSON.parse(s);
    this.vertices = v; this.arcs = a; this.nextId = n; this.selected = null;
    this._changed();
  }

  clear() {
    if (!this.vertices.length) return;
    this._snapshot();
    this.vertices = []; this.arcs = []; this.selected = null;
    this._changed();
  }

  // The dual (opposite) quiver: every arrow reversed. The drawing is turned
  // upside down at the same time, so that a tidy drawing stays tidy.
  dual() {
    if (!this.arcs.length) return;
    this._snapshot();
    this.arcs = this.arcs.map(([a, b]) => [b, a]);
    const ys = this.vertices.map((v) => v.y), mid = (Math.min(...ys) + Math.max(...ys)) / 2;
    const target = new Map(this.vertices.map((v) => [v.id, { x: v.x, y: 2 * mid - v.y }]));
    this.selected = null;
    this._changed();
    this._moveTo(target, true);
  }

  // Replace the drawing (positions are laid out afresh). arcs in positions.
  load(m, arcs, { record = true } = {}) {
    if (record) this._snapshot();
    this.vertices = Array.from({ length: m }, (_, i) => ({ id: i, x: W / 2, y: H / 2 }));
    this.nextId = m;
    this.arcs = arcs.map(([a, b]) => [a, b]);
    this.selected = null;
    this.tidy({ animate: false, record: false });
    this._changed();
  }

  _connected(a, b) {
    const adj = new Map(this.vertices.map((v) => [v.id, []]));
    for (const [x, y] of this.arcs) { adj.get(x).push(y); adj.get(y).push(x); }
    const seen = new Set([a]), stack = [a];
    while (stack.length) {
      const u = stack.pop();
      if (u === b) return true;
      for (const w of adj.get(u)) if (!seen.has(w)) { seen.add(w); stack.push(w); }
    }
    return false;
  }

  _addVertex(x, y) {
    if (this.vertices.length >= this.max) {
      this.onMessage(`The database has trees with at most ${this.max} vertices.`);
      return null;
    }
    const v = { id: this.nextId++, x: clamp(x, PAD, W - PAD), y: clamp(y, PAD, H - PAD) };
    this.vertices.push(v);
    return v;
  }

  _addArc(a, b) {
    if (a === b || this._connected(a, b)) return false;
    this.arcs.push([a, b]);
    return true;
  }

  _deleteVertex(id) {
    this._snapshot();
    this.vertices = this.vertices.filter((v) => v.id !== id);
    this.arcs = this.arcs.filter(([a, b]) => a !== id && b !== id);
    if (this.selected === id) this.selected = null;
    this._changed();
  }

  _deleteArc(i) {
    this._snapshot();
    this.arcs.splice(i, 1);
    this._changed();
  }

  _reverseArc(i) {
    this._snapshot();
    const [a, b] = this.arcs[i];
    this.arcs[i] = [b, a];
    this._changed();
  }

  _changed() {
    this.render();
    this.onChange(this);
  }

  // ---------------------------------------------------------------- tidy
  // Lay the drawing out as a Hasse diagram (hasseLayout), keeping its
  // left-to-right order.
  tidy({ animate = true, record = true } = {}) {
    const vs = this.vertices;
    if (!vs.length) return;
    if (record) this._snapshot();
    const ids = vs.map((v) => v.id);
    const { level, maxLevel, x } = hasseLayout(ids, this.arcs, new Map(vs.map((v) => [v.id, v.x])));
    const xs = ids.map((u) => x.get(u));
    const lo = Math.min(...xs), hi = Math.max(...xs), mid = (lo + hi) / 2;
    const gapX = hi > lo ? Math.min(90, (W - 2 * PAD) / (hi - lo)) : 0;
    const gapY = maxLevel ? Math.min(95, (H - 2 * PAD) / maxLevel) : 0;
    const target = new Map();
    for (const u of ids) {
      target.set(u, {
        x: W / 2 + (x.get(u) - mid) * gapX,
        y: maxLevel ? H / 2 + (maxLevel / 2 - level.get(u)) * gapY : H / 2,
      });
    }
    this._moveTo(target, animate);
  }

  _moveTo(target, animate) {
    cancelAnimationFrame(this.anim);
    const start = new Map(this.vertices.map((v) => [v.id, { x: v.x, y: v.y }]));
    const t0 = performance.now(), dur = animate ? 320 : 0;
    const step = (now) => {
      const s = dur ? Math.min(1, (now - t0) / dur) : 1;
      const e = 1 - Math.pow(1 - s, 3);
      for (const v of this.vertices) {
        const a = start.get(v.id), b = target.get(v.id);
        if (!a || !b) continue;
        v.x = a.x + (b.x - a.x) * e;
        v.y = a.y + (b.y - a.y) * e;
      }
      this.render();
      if (s < 1) this.anim = requestAnimationFrame(step);
    };
    if (dur) this.anim = requestAnimationFrame(step); else step(t0);
  }

  // ---------------------------------------------------------------- input
  _point(evt) {
    const pt = this.svg.createSVGPoint();
    pt.x = evt.clientX; pt.y = evt.clientY;
    return pt.matrixTransform(this.svg.getScreenCTM().inverse());
  }

  _bind() {
    const svg = this.svg;
    let press = null;                 // {kind, id|index, x0, y0, moved}
    let hold = null;                  // the long-press timer of a touch on a vertex or an arrow
    let heldAt = -Infinity;           // when a long press last deleted something
    const remove = (t) => {
      if (t.dataset.vertex !== undefined) this._deleteVertex(+t.dataset.vertex);
      else this._deleteArc(+t.dataset.arc);
    };
    svg.addEventListener("pointerdown", (e) => {
      if (e.button !== 0) return;
      const t = e.target.closest("[data-vertex],[data-arc]");
      const p = this._point(e);
      press = { x0: p.x, y0: p.y, moved: false, target: t };
      clearTimeout(hold);
      if (t && e.pointerType !== "mouse") {
        hold = setTimeout(() => {
          press = null;               // so lifting the finger does nothing more
          heldAt = performance.now();
          if (navigator.vibrate) navigator.vibrate(12);
          remove(t);
        }, HOLD_MS);
      }
      if (t && t.dataset.vertex !== undefined) {
        const v = this.vertices.find((v) => v.id === +t.dataset.vertex);
        press.vertex = v;
        press.dx = v.x - p.x; press.dy = v.y - p.y;
        try { svg.setPointerCapture(e.pointerId); } catch {}   // keep dragging outside the box
      }
    });
    svg.addEventListener("pointermove", (e) => {
      if (!press) return;
      const p = this._point(e);
      if (Math.hypot(p.x - press.x0, p.y - press.y0) > 6) clearTimeout(hold);   // not held still
      if (!press.vertex) return;
      if (!press.moved && Math.hypot(p.x - press.x0, p.y - press.y0) > 4) {
        press.moved = true;
        this._snapshot();
      }
      if (press.moved) {
        press.vertex.x = clamp(p.x + press.dx, PAD, W - PAD);
        press.vertex.y = clamp(p.y + press.dy, PAD, H - PAD);
        this.render();
      }
    });
    svg.addEventListener("pointercancel", () => { clearTimeout(hold); press = null; });
    svg.addEventListener("pointerup", (e) => {
      clearTimeout(hold);
      if (!press) return;
      const p = this._point(e);
      const { target, moved } = press;
      press = null;
      if (moved) return;
      if (target && target.dataset.vertex !== undefined) {
        this._clickVertex(+target.dataset.vertex);
      } else if (target && target.dataset.arc !== undefined) {
        this._reverseArc(+target.dataset.arc);
      } else {
        this._clickEmpty(p.x, p.y);
      }
    });
    svg.addEventListener("pointerover", (e) => {
      const t = e.target.closest("[data-vertex],[data-arc]");
      this._setHover(t ? (t.dataset.vertex !== undefined ? "vertex" : "arc") : null);
    });
    svg.addEventListener("pointerleave", () => this._setHover(null));
    svg.addEventListener("contextmenu", (e) => {
      // A Control-click on a Mac is a left click that also opens the context
      // menu: forget the press, so the pointerup that follows does nothing.
      // Android opens it after a long press too: whichever of it and our own
      // long-press timer comes first deletes, and the other does nothing.
      press = null;
      clearTimeout(hold);
      const t = e.target.closest("[data-vertex],[data-arc]");
      const justHeld = performance.now() - heldAt < 1000;
      if (t || justHeld) e.preventDefault();
      if (t && !justHeld) remove(t);
    });
    window.addEventListener("keydown", (e) => {
      if (e.target.closest && e.target.closest("input, textarea, select")) return;
      if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === "z") { e.preventDefault(); this.undo(); }
      else if (e.key === "Escape") { this.selected = null; this.render(); }
      else if ((e.key === "Delete" || e.key === "Backspace") && this.selected !== null) {
        e.preventDefault(); this._deleteVertex(this.selected);
      }
    });
  }

  _setHover(what) {
    if (what === this.hover) return;
    this.hover = what;
    this._emit();
  }

  _emit() {
    const st = { vertices: this.vertices.length, selected: this.selected !== null, hover: this.hover };
    const key = JSON.stringify(st);
    if (key !== this._lastState) { this._lastState = key; this.onState(st); }
  }

  _clickVertex(id) {
    if (this.selected === null) { this.selected = id; this.render(); return; }
    if (this.selected === id) { this.selected = null; this.render(); return; }
    const from = this.selected;
    this._snapshot();
    if (this._addArc(from, id)) {
      this.selected = id;
      this._changed();
    } else {
      this.history.pop();
      this.selected = id;
      this.render();
    }
  }

  _clickEmpty(x, y) {
    this._snapshot();
    const v = this._addVertex(x, y);
    if (!v) { this.history.pop(); return; }
    if (this.selected !== null) this._addArc(this.selected, v.id);
    this.selected = v.id;
    this._changed();
  }

  // --------------------------------------------------------------- render
  render() {
    const { gArcs, gVerts } = this;
    gArcs.replaceChildren();
    gVerts.replaceChildren();
    this.hint.style.display = this.vertices.length ? "none" : "";
    const at = new Map(this.vertices.map((v) => [v.id, v]));
    this.arcs.forEach(([a, b], i) => {
      const p = at.get(a), q = at.get(b);
      const dx = q.x - p.x, dy = q.y - p.y, L = Math.hypot(dx, dy) || 1;
      const ux = dx / L, uy = dy / L;
      const x1 = p.x + ux * (R + 2), y1 = p.y + uy * (R + 2);
      const x2 = q.x - ux * (R + 3), y2 = q.y - uy * (R + 3);        // the tip
      const bx = x2 - ux * HEAD, by = y2 - uy * HEAD;                // the middle of its base
      const f = (v) => v.toFixed(1);
      const g = el("g", { "data-arc": i, class: "arc" }, gArcs);
      el("line", { x1, y1, x2, y2, class: "arc-hit" }, g);
      el("line", { x1, y1, x2: bx + ux, y2: by + uy, class: "arc-line" }, g);
      // the head is drawn here rather than as an SVG marker, so it lights up
      // with its arrow on hover
      el("path", {
        d: `M ${f(x2)} ${f(y2)} L ${f(bx - uy * HALF)} ${f(by + ux * HALF)} L ${f(bx + uy * HALF)} ${f(by - ux * HALF)} Z`,
        class: "arc-head",
      }, g);
    });
    for (const v of this.vertices) {
      const g = el("g", {
        "data-vertex": v.id,
        class: "vertex" + (v.id === this.selected ? " selected" : ""),
        transform: `translate(${v.x.toFixed(1)} ${v.y.toFixed(1)})`,
      }, gVerts);
      el("circle", { r: R + 7, class: "vertex-halo" }, g);
      el("circle", { r: R, class: "vertex-dot" }, g);
    }
    this._emit();
  }
}

function clamp(x, lo, hi) { return Math.max(lo, Math.min(hi, x)); }
