export function main() {
  try { return "a".repeat(-1); } catch (e) { return e.name; }
}
