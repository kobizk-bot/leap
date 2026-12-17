export function main() {
  const o = {}; let v = 0; Object.defineProperty(o, "x", {get: function(){return v;}, set: function(n){v = n;}, configurable: true}); Object.freeze(o); o.x = 5; return [o.x, Object.isFrozen(o), Object.getOwnPropertyDescriptor(o, "x")];
}
