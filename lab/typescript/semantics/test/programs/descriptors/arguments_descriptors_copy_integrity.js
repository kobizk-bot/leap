export function main() {
  function f(){const ds = Object.getOwnPropertyDescriptors(arguments); const clone = Object.assign({}, ds); for (const k of Object.getOwnPropertyNames(clone)) {Object.defineProperty(clone, k, {writable: false, configurable: false});} Object.preventExtensions(clone); return [Object.isSealed(clone), Object.isFrozen(clone)];} return f();
}
