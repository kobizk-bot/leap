export function main() {
  const a = [1, 2]; Object.defineProperty(a, "0", {writable: false, enumerable: false}); return [Object.keys(a), Object.getOwnPropertyDescriptor(a, "0"), a.length];
}
