class Point { get [Symbol.toStringTag]() { return "Point"; } }
export function main() {
  const r = [Object.prototype.toString.call(new Point()), Object.prototype.toString.call({ [Symbol.toStringTag]: 5 }),
    Object.prototype.toString.call([]), Object.prototype.toString.call(Object.assign([], { [Symbol.toStringTag]: "X" })),
    String(Math), String(JSON), Object.prototype.toString.call(Symbol.prototype), Object.prototype.toString.call(function () {})];
  return r;
}
