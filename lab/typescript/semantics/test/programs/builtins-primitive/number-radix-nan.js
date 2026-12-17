export function main() {
  try { return (1).toString(NaN); } catch (e) { return e.name; }
}
