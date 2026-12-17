export function main() {
  const a = [];
  const before = Object.getOwnPropertyDescriptor(a, "length");
  Object.freeze(a);
  return [before, Object.isSealed(a), Object.isFrozen(a), Object.getOwnPropertyDescriptor(a, "length")];
}
