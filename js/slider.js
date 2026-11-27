// A GeoGebra-style slider for a whole number: it snaps to each value, has a
// dot and a number at each (the current one stands out), and a label. The
// native range input lies on top with only its knob showing (.slider in
// style.css), so keys, touch and screen readers work as usual.
//
//   new Slider(root, { label: "Rank", valueText: (v) => `rank ${v}`,
//                      min: 1, max: 3, value: 2, onInput })
//
// root is an empty element with an id. valueText(v) is what a screen reader
// says for the value v. onInput(v) is called when the reader picks a new
// value, never by set().

function el(tag, cls, parent) {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  parent.appendChild(e);
  return e;
}

export class Slider {
  constructor(root, { label, valueText = String, min, max, value, onInput }) {
    this.valueText = valueText;
    this.onInput = onInput;
    this.current = null;
    const id = `${root.id}-range`;
    this.label = el("label", "slider-label", root);
    this.label.htmlFor = id;
    this.label.textContent = label;
    this.body = el("div", "slider-body", root);
    const rail = el("div", "slider-rail", this.body);
    rail.setAttribute("aria-hidden", "true");
    el("div", "slider-fill", rail);
    this.ticks = el("div", "slider-ticks", this.body);
    this.input = el("input", "", this.body);
    Object.assign(this.input, { type: "range", id, step: 1 });
    this.input.addEventListener("input", () => this._pick(+this.input.value));
    this.setRange(min, max, value);
  }

  get value() { return this.current; }
  get max() { return +this.input.max; }

  // One dot and number per value from min to max.
  setRange(min, max, value = this.current) {
    this.input.min = min;
    this.input.max = max;
    this.ticks.replaceChildren();
    for (let v = min; v <= max; v++) {
      const t = el("div", "slider-tick", this.ticks);
      t.dataset.v = v;
      t.style.left = `${max > min ? ((v - min) / (max - min)) * 100 : 0}%`;
      const b = el("button", "", t);
      b.type = "button";
      b.textContent = v;
      b.tabIndex = -1;                   // the slider itself takes the keys
      b.addEventListener("click", () => this._pick(v));
    }
    this.body.style.setProperty("--steps", Math.max(1, max - min));
    this.set(value);
  }

  // Show v, clamped to the range. Does not call onInput.
  set(v) {
    const min = +this.input.min, max = +this.input.max;
    v = Math.min(max, Math.max(min, v));
    this.current = v;
    this.input.value = v;
    this.input.setAttribute("aria-valuetext", this.valueText(v));
    this.body.style.setProperty("--frac", max > min ? (v - min) / (max - min) : 0);
    for (const t of this.ticks.children) {
      t.classList.toggle("on", +t.dataset.v <= v);
      t.classList.toggle("current", +t.dataset.v === v);
    }
  }

  // Dim the number of value v, with `why` as its tooltip; why = "" undims it.
  mark(v, why) {
    const t = this.ticks.querySelector(`[data-v="${v}"]`);
    if (!t) return;
    t.classList.toggle("missing", Boolean(why));
    t.firstChild.title = why;
  }

  _pick(v) {
    if (v === this.current) return;
    this.set(v);
    this.onInput(this.current);
  }
}
