export function main() {
  try { return JSON.parse("{\"a\":1,}"); } catch (e) { return e.name; }
}
