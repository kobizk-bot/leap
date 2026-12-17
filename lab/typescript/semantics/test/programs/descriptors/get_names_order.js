export function main() {
  const o = {b: 0, 3: 3, 1: 1}; Object.defineProperty(o, "a", {}); return Object.getOwnPropertyNames(o);
}
