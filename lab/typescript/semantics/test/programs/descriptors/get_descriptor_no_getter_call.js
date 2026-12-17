export function main() {
  const o = {}; Object.defineProperty(o, "x", {get: function(){throw 2;}}); return typeof Object.getOwnPropertyDescriptor(o, "x").get;
}
