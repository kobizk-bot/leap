export function main() {
  try { return JSON.parse("\"\\x41\""); } catch (e) { return e.name; }
}
