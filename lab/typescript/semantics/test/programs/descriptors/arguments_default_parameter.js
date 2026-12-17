export function main() {
  function f(x = arguments[1]){return [x, [...arguments]];} return f(undefined, 8);
}
