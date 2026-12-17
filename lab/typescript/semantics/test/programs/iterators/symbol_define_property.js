export function main() {
  const s = Symbol("d");
  const o = {};
  Object.defineProperty(o, s, { value: 1, writable: false, enumerable: true, configurable: false });
  const d = Object.getOwnPropertyDescriptor(o, s);
  const r = [d.value, d.writable, d.enumerable, d.configurable];
  try { o[s] = 2; } catch (e) { r.push(e.name); }
  Object.defineProperties(o, { [Symbol.iterator]: { value: 5, enumerable: true } });
  r.push(o[Symbol.iterator], Object.getOwnPropertySymbols(o).length);
  return r;
}
