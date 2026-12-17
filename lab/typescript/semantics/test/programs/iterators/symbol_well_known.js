export function main() {
  const names = ["asyncIterator", "hasInstance", "isConcatSpreadable", "iterator", "match", "matchAll", "replace", "search", "species", "split", "toPrimitive", "toStringTag", "unscopables"];
  const d = Object.getOwnPropertyDescriptor(Symbol, "iterator");
  return [names.map(n => Symbol[n].description), names.every(n => typeof Symbol[n] === "symbol"), d.writable, d.enumerable, d.configurable, Symbol.keyFor(Symbol.match)];
}
