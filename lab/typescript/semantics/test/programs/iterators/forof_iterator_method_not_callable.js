export function main() {
  const r = [];
  for (const m of [1, "f", {}, null, undefined]) {
    try { for (const x of { [Symbol.iterator]: m }) {} r.push("ok"); } catch (e) { r.push(e.name); }
  }
  return r;
}
