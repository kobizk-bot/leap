export function main() {
  const o = {}; Object.defineProperty(o, "x", {get: undefined, set: undefined}); return Object.getOwnPropertyDescriptor(o, "x");
}
