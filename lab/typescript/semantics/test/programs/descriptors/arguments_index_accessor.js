export function main() {
  function f(){Object.defineProperty(arguments, "0", {get: function(){return 7;}}); return [...arguments];} return f(1);
}
