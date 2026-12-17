export function main() {
  try { return NaN.toFixed(Infinity); } catch (e) { return e.name; }
}
