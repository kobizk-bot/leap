export function main() {
  function f(){Object.seal(arguments); arguments[0] = 5; return [arguments[0], Object.isSealed(arguments), Object.isFrozen(arguments)];} return f(1);
}
