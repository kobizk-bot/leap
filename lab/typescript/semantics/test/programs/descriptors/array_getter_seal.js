export function main() {
  const a = [];
  Object.defineProperty(a, "0", {get: function() {return 2;}, configurable: true});
  Object.seal(a);
  return [a[0], Object.isSealed(a), Object.getOwnPropertyDescriptor(a, "0"), Object.getOwnPropertyDescriptor(a, "length")];
}
