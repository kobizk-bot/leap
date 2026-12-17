export function main() {
  const p = {x: 1}; const o = {}; return [Object.setPrototypeOf(o, p) === o, o.x, Object.getPrototypeOf(o) === p];
}
