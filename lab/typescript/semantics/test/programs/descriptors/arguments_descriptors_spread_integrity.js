export function main() {
  function f(){const ds = {...Object.getOwnPropertyDescriptors(arguments)}; for (const k of Object.getOwnPropertyNames(ds)) {Object.defineProperty(ds, k, {writable: false, configurable: false});} Object.preventExtensions(ds); return [Object.isSealed(ds), Object.isFrozen(ds)];} return f();
}
