export function main() {
  const a = Object.freeze([, 1, ,]); return [a, Object.getOwnPropertyNames(a), Object.isFrozen(a)];
}
