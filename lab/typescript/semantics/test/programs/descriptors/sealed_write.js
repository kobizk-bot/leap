export function main() {
  const o = Object.seal({x: 1}); o.x = 2; return o.x;
}
