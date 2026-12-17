export function main() {
  try { return JSON.parse("1e+"); } catch (e) { return e.name; }
}
