export function main() {
  function f(){Object.freeze(arguments); return [Object.isFrozen(arguments), Object.getOwnPropertyDescriptors(arguments)];} return f(1);
}
