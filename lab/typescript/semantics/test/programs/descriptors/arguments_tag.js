export function main() {
  function f(){return [Object.prototype.toString.call(arguments), Array.isArray(arguments), Object.getPrototypeOf(arguments) === Object.prototype];} return f();
}
