export function main() {
  const x = {}; x.self = x; try { return JSON.stringify(x); } catch (e) { return e.name; }
}
