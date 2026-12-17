export function main() {
  const a = Object.seal([1, 2]); a[0] = 9; return [a, Object.isSealed(a), Object.isFrozen(a), Object.getOwnPropertyDescriptors(a)];
}
