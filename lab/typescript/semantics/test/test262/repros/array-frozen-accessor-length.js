export function main() {
  const array = [];
  Object.defineProperty(array, "0", {get: function() {return 1;}, configurable: true});
  Object.seal(array);
  return [Object.getOwnPropertyDescriptor(array, "length").writable, Object.isFrozen(array)];
}
