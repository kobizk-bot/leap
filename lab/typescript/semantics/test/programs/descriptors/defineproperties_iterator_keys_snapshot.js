export function main() {
  function f(){const ds = Object.getOwnPropertyDescriptors(arguments); const source = {}; Object.defineProperty(source, "x", {enumerable: true, get: function(){Object.assign(source, ds); return {value: 1};}}); const result = Object.defineProperties({}, source); try {return [...result];} catch(e){return e instanceof TypeError;}} return f();
}
