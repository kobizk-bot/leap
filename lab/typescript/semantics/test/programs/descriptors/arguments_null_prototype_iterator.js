export function main() {
  function f(){Object.setPrototypeOf(arguments, null); return [...arguments];} return f(1, 2);
}
