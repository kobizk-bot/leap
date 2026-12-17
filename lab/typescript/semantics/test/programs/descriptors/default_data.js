export function main() {
  const o = {}; Object.defineProperty(o, "x", {value: 3}); return Object.getOwnPropertyDescriptor(o, "x");
}
