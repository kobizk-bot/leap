export function main() {
  try { return JSON.parse("\"\n\""); } catch (e) { return e.name; }
}
