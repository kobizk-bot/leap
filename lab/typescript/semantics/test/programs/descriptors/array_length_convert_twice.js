export function main() {
  const a = [1, 2]; let n = 0; const v = {valueOf: function(){n++; return 1;}}; Object.defineProperty(a, "length", {value: v}); return [a, n];
}
