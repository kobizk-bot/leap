export function main() {
  const o = {}; Object.defineProperty(o, "x", {}); return Object.getOwnPropertyDescriptor(o, "x");
}
