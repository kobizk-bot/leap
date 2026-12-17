export function main() {
  try { return JSON.parse("/*x*/1"); } catch (e) { return e.name; }
}
