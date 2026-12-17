export function main() {
  const s = Symbol();
  const r = [];
  for (const f of [() => +s, () => s * 1, () => s - 0, () => s < 1, () => -s, () => ~s, () => Number(s), () => Math.abs(s), () => [1, 2][s]]) {
    try { r.push(String(f())); } catch (e) { r.push(e.name); }
  }
  return r;
}
