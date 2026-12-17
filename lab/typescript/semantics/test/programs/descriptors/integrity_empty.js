export function main() {
  const o = Object.preventExtensions({}); return [Object.isSealed(o), Object.isFrozen(o)];
}
