export function main() {
  try { return String.fromCodePoint(1.5); } catch (e) { return e.name; }
}
