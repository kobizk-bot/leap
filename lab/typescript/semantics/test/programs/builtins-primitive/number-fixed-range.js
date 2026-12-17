export function main() {
  try { return (1).toFixed(101); } catch (e) { return e.name; }
}
