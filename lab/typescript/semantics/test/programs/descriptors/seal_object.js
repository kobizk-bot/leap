export function main() {
  const o = {x: 1}; return [Object.seal(o) === o, Object.isSealed(o), Object.isFrozen(o), Object.getOwnPropertyDescriptor(o, "x")];
}
