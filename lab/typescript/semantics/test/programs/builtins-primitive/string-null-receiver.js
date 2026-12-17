export function main() {
  try { return String.prototype.charAt.call(null); } catch (e) { return e.name; }
}
