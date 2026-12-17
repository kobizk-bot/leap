export function main() {
  return [Set.prototype.keys === Set.prototype.values, Set.prototype[Symbol.iterator] === Set.prototype.values,
    Set.prototype.values.name, Set.prototype.add.length, Set[Symbol.species] === Set,
    Object.prototype.toString.call(new Set().values()), Set.prototype[Symbol.toStringTag]];
}
