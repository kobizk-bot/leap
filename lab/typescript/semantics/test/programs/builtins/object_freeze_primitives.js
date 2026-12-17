export function main() {
  return [Object.freeze(1),Object.freeze(null),Object.isFrozen(1),Object.isFrozen(undefined),Object.isFrozen({})];
}
