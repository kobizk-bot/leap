export function main() {
  function f(){const a = arguments; Object.defineProperty(a, "length", {writable: false, configurable: false}); Object.preventExtensions(a); const before = [Object.isSealed(a), Object.isFrozen(a)]; Object.freeze(a); return [before, Object.isFrozen(a)];} return f();
}
