export function main() {
  const iterProto = Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));
  const it = new Map().keys();
  return [iterProto[Symbol.iterator].call(5), Object.getPrototypeOf(Object.getPrototypeOf(it)) === iterProto,
    Object.getPrototypeOf(Object.getPrototypeOf(""[Symbol.iterator]())) === iterProto,
    Object.getPrototypeOf(Object.getPrototypeOf(new Set().values())) === iterProto,
    Object.getPrototypeOf(iterProto) === Object.prototype, Object.prototype.toString.call(Object.create(iterProto))];
}
