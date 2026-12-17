export function main() {
  const d = Object.getOwnPropertyDescriptor(Map.prototype, "size");
  const s = Object.getOwnPropertyDescriptor(Map, Symbol.species);
  return [typeof d.get, d.set, d.get.name, s.get.name, Map[Symbol.species] === Map, Map.length, Map.name,
    Map.prototype.set.length, Map.groupBy.length, Map.prototype[Symbol.toStringTag], Object.prototype.toString.call(new Map())];
}
