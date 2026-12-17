export function main() {
  const s1 = Symbol("one"), s2 = Symbol("two");
  const o = { [s2]: 1, b: 2, 1: 3, [s1]: 4, a: 5, 0: 6 };
  const syms = Object.getOwnPropertySymbols(o);
  return [Object.getOwnPropertyNames(o), syms.length, syms[0] === s2, syms[1] === s1, Object.keys(o), JSON.stringify(Object.getOwnPropertyDescriptors(o))];
}
