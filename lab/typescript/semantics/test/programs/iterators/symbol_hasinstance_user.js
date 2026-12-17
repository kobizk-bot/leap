class Even { static [Symbol.hasInstance](n) { return n % 2 === 0; } }
export function main() {
  const r = [2 instanceof Even, 3 instanceof Even];
  const callable = { [Symbol.hasInstance]: () => 1 };
  r.push({} instanceof callable);
  try { ({}) instanceof { [Symbol.hasInstance]: 1 }; } catch (e) { r.push(e.name); }
  try { ({}) instanceof {}; } catch (e) { r.push(e.name); }
  r.push(Function.prototype[Symbol.hasInstance].call(Array, []), Function.prototype[Symbol.hasInstance].call({}, {}));
  const d = Object.getOwnPropertyDescriptor(Function.prototype, Symbol.hasInstance);
  r.push(d.writable, d.enumerable, d.configurable);
  return r;
}
