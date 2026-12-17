export function main() {
  const o = {}; const p = {x: 1}; o.__proto__ = p; return [o.__proto__ === p, o.x, Object.hasOwn(o, "__proto__")];
}
