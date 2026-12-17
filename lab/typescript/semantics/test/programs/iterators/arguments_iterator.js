export function main() {
  function f() { return [[...arguments], arguments[Symbol.iterator] === Array.prototype.values, Object.getOwnPropertyDescriptor(arguments, Symbol.iterator).enumerable]; }
  function g() { const out = []; for (const a of arguments) out.push(a); return out; }
  return [f(1, 2), g("x", "y")];
}
