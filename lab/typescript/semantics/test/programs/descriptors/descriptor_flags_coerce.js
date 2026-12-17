export function main() {
  const o = {}; Object.defineProperty(o, "x", {value: 1, writable: "yes", enumerable: 0, configurable: {}}); return Object.getOwnPropertyDescriptor(o, "x");
}
