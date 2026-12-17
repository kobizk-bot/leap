export function main() {
  const a = [1]; Object.defineProperty(a, "0", {get: function(){a[1] = 4; return 3;}}); return [...a];
}
