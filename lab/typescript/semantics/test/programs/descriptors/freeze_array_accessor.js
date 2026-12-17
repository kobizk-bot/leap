export function main() {
  const a = []; let n = 1; Object.defineProperty(a, "0", {get: function(){return n;}, set: function(v){n = v;}, configurable: true}); Object.freeze(a); a[0] = 5; return [a[0], Object.isFrozen(a), Object.getOwnPropertyDescriptor(a, "0")];
}
