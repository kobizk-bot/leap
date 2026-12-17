const key = Symbol("method");
class A { [key]() { return "a"; } static [Symbol.iterator]() { return [1, 2][Symbol.iterator](); } }
class B extends A { [key]() { return "b" + super[key](); } }
export function main() {
  return [new B()[key](), [...A], Object.getOwnPropertySymbols(A.prototype).length, Object.getOwnPropertyDescriptor(A.prototype, key).enumerable];
}
