export function main() {
  const a = Object.seal([1]); a.length = 3; return [a, Object.isSealed(a), Object.isFrozen(a)];
}
