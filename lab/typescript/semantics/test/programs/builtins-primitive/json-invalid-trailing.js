export function main() {
  try { return JSON.parse("[1,]"); } catch (e) { return e.name; }
}
