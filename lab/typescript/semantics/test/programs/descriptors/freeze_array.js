export function main() {
  const a = Object.freeze([1, 2]); return [a, Object.isSealed(a), Object.isFrozen(a), Object.getOwnPropertyDescriptors(a)];
}
