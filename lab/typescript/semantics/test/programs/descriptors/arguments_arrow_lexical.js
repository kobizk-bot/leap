export function main() {
  function f(){return (() => [...arguments])();} return f(1, 2);
}
