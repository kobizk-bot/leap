export function main() {
  const s = Symbol("w");
  const o = Object(s);
  return [typeof o, o.valueOf() === s, o == s, s == o, o === s, o.description, o instanceof Symbol, Object.prototype.toString.call(s), Object.prototype.toString.call(o), String(o)];
}
