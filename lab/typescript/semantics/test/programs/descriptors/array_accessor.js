export function main() {
  const a = []; Object.defineProperty(a, "2", {get: function(){return 8;}, enumerable: true}); return [a.length, a[2], Object.getOwnPropertyDescriptor(a, "2"), [...a]];
}
