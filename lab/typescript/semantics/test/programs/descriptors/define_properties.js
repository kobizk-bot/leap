export function main() {
  const o = {}; return [Object.defineProperties(o, {x: {value: 1, enumerable: true}, y: {value: 2}}) === o, Object.getOwnPropertyDescriptors(o)];
}
