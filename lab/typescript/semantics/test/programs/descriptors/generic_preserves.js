export function main() {
  const o = {x: 1}; Object.defineProperty(o, "x", {enumerable: false}); return [Object.keys(o), Object.getOwnPropertyDescriptor(o, "x")];
}
