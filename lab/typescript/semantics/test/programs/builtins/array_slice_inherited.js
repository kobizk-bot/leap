export function main() {
  const p={1:7};const a=Object.create(p);a.length=3;return Array.prototype.slice.call(a);
}
