export function main() {
  const o = {x: 1}; Object.defineProperty(o, "x", {value: 2}); return Object.getOwnPropertyDescriptor(o, "x");
}
