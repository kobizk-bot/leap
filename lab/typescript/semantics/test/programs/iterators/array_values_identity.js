export function main() {
  return [Array.prototype[Symbol.iterator] === Array.prototype.values, Array.prototype.values.name, Array.prototype.keys.length,
    Object.getOwnPropertyDescriptor(Array.prototype, Symbol.iterator).enumerable, Array.prototype.entries.name];
}
