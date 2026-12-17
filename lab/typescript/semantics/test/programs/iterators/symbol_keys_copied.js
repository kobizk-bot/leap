export function main() {
  const s = Symbol("s"), h = Symbol("h");
  const src = { a: 1, [s]: 2 };
  Object.defineProperty(src, h, { value: 3, enumerable: false });
  const spread = { ...src };
  const assigned = Object.assign({}, src);
  const { a, ...rest } = src;
  return [spread[s], spread[h], assigned[s], assigned[h], rest[s], Object.getOwnPropertySymbols(rest).length, Object.keys(spread)];
}
