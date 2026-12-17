export function main() {
  function f(){return [Object.hasOwn(arguments, "callee"), Object.hasOwn(arguments, "caller"), Object.keys(arguments), arguments.length];} return f(1, 2);
}
