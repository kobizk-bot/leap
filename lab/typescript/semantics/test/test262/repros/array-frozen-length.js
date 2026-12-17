export function main() {
  const array = Object.preventExtensions([]);
  return [Object.getOwnPropertyDescriptor(array, "length").writable, Object.isFrozen(array)];
}
