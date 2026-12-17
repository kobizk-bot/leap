export function main() {
  const s = Symbol("x");
  const r = [];
  for (const f of [() => "" + s, () => `${s}`, () => s + "", () => [s].join(), () => new String(s), () => "a".concat(s), () => parseInt(s)]) {
    try { f(); r.push("ok"); } catch (e) { r.push(e.name); }
  }
  return r;
}
