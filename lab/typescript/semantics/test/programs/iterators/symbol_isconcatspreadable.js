export function main() {
  const arrayLike = { length: 2, 0: "a", 1: "b", [Symbol.isConcatSpreadable]: true };
  const notSpread = [3, 4];
  notSpread[Symbol.isConcatSpreadable] = false;
  return [[1].concat(arrayLike), [1].concat(notSpread).length, [1].concat({ length: 1, 0: "z" }).length];
}
