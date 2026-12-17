export function main() {
  const a = [1]; Object.defineProperty(a, "length", {writable: false}); Object.defineProperty(a, "length", {value: 1}); return Object.getOwnPropertyDescriptor(a, "length");
}
