export function main() {
  try { return String.fromCodePoint(Infinity); } catch (e) { return e.name; }
}
