export function main() {
  try { return JSON.parse("[1,,2]"); } catch (e) { return e.name; }
}
