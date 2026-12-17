export function main() {
  try { return String.fromCodePoint(NaN); } catch (e) { return e.name; }
}
