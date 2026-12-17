export function main() {
  const s = "a\u{1F600}b\uD800c\uDC00";
  const it = s[Symbol.iterator]();
  return [[...s], [...s].length, it.next(), Object.prototype.toString.call(it), [..."" ]];
}
