export function main() {
  try { return "".repeat(Infinity); } catch (e) { return e.name; }
}
