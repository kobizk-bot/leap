export function main() {
  function f(){const ds = Object.getOwnPropertyDescriptors(arguments); const source = {}; Object.defineProperty(source, "x", {enumerable: true, get: function(){Object.assign(source, ds); return 1;}}); const result = Object.assign({}, source); Object.defineProperty(result, "x", {writable: false, configurable: false}); Object.preventExtensions(result); return Object.isFrozen(result);} return f();
}
