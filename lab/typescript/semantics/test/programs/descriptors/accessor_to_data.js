export function main() {
  const o = {}; Object.defineProperty(o, "x", {get: function(){return 7;}, configurable: true}); Object.defineProperty(o, "x", {value: 4}); return Object.getOwnPropertyDescriptor(o, "x");
}
