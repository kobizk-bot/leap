export function main() {
  try { return JSON.parse("01"); } catch (e) { return e.name; }
}
