export function main() {
  function f(x){arguments[0] = 2; const before = x; x = 3; return [before, x, arguments[0]];} return f(1);
}
