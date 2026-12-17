export function main() {
  return [Object.freeze(1), Object.seal(null), Object.preventExtensions(undefined), Object.isFrozen(1), Object.isSealed(null)];
}
