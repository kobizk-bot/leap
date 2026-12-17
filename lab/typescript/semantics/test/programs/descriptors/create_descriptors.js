export function main() {
  const o = Object.create(null, {x: {value: 2, enumerable: true}}); return [Object.getPrototypeOf(o), Object.getOwnPropertyDescriptor(o, "x")];
}
