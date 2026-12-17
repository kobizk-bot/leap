export function main() {
  const named = Symbol("tag"), anon = Symbol();
  const o = { [named]() {}, [anon]() {}, [Symbol.iterator]: function () {}, f: () => {} };
  const g = { get [named]() { return 0; }, set [named](v) {} };
  const d = Object.getOwnPropertyDescriptor(g, named);
  class C { static [named] = () => 1; [anon] = function () {}; }
  return [o[named].name, o[anon].name, o[Symbol.iterator].name, d.get.name, d.set.name, C[named].name, new C()[anon].name,
    [][Symbol.iterator].name, ""[Symbol.iterator].name, Function.prototype[Symbol.hasInstance].name, Symbol.prototype[Symbol.toPrimitive].name];
}
