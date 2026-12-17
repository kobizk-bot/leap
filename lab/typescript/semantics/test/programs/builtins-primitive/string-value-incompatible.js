export function main() {
  try { return String.prototype.valueOf.call(1); } catch (e) { return e.name; }
}
