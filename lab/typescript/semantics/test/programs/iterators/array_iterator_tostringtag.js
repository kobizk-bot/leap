export function main() {
  const it = [].values();
  const proto = Object.getPrototypeOf(it);
  const d = Object.getOwnPropertyDescriptor(proto, Symbol.toStringTag);
  return [Object.prototype.toString.call(it), d.value, d.writable, d.enumerable, d.configurable, Object.getOwnPropertyNames(proto), proto.next.length];
}
