export function main() {
  const o = {}; Object.defineProperty(o, "x", {value: 1, writable: true}); Object.defineProperty(o, "x", {value: 2, writable: false}); return Object.getOwnPropertyDescriptor(o, "x");
}
