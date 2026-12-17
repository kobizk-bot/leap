export function main() {
  const array = Object.preventExtensions([]);
  Object.freeze(array);
  return Object.getOwnPropertyDescriptor(array, "length").writable;
}
