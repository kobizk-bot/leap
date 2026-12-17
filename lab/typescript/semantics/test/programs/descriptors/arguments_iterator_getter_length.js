export function main() {
  function f(){let reads = 0; Object.defineProperty(arguments, "length", {get: function(){reads++; return 2;}}); const out = [...arguments]; return [out, reads];} return f(1, 2);
}
