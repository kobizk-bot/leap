export function main() {
  const d = Object.create({value: 4, writable: true, enumerable: true}); const o = {}; Object.defineProperty(o, "x", d); return Object.getOwnPropertyDescriptor(o, "x");
}
