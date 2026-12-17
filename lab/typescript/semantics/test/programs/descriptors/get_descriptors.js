export function main() {
  const o = {x: 1}; Object.defineProperty(o, "y", {get: function(){throw 2;}, enumerable: true}); return Object.getOwnPropertyDescriptors(o);
}
