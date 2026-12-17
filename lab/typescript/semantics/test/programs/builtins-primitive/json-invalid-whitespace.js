export function main() {
  try { return JSON.parse("\ufeff0"); } catch (e) { return e.name; }
}
