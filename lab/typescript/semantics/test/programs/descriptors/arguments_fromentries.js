export function main() {
  function f() {return Object.fromEntries(arguments);}
  return f(["a", 1], ["b", 2]);
}
