export function main() {
  const o = {x: 1}; const d = Object.getOwnPropertyDescriptor(o, "x"); d.value = 9; return [o.x, Object.keys(d)];
}
