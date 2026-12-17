export function main() {
  function f(){const a = arguments; Object.defineProperty(a, "0", {get: function(){a[1] = 4; a.length = 2; return 3;}}); return [...a];} return f(1);
}
