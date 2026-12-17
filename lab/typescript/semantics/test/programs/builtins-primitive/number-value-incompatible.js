export function main() {
  try { return Number.prototype.valueOf.call("1"); } catch (e) { return e.name; }
}
