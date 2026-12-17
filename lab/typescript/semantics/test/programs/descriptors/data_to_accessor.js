export function main() {
  const o = {x: 1}; Object.defineProperty(o, "x", {get: function() {return 7;}}); return [o.x, Object.getOwnPropertyDescriptor(o, "x")];
}
