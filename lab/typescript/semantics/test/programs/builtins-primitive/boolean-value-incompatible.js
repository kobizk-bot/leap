export function main() {
  try { return Boolean.prototype.valueOf.call(1); } catch (e) { return e.name; }
}
