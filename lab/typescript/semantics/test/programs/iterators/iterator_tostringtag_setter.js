export function main() {
  const iterProto = Object.getPrototypeOf(Object.getPrototypeOf([].values()));
  const d = Object.getOwnPropertyDescriptor(iterProto, Symbol.toStringTag);
  const o = Object.create(iterProto);
  o[Symbol.toStringTag] = "Mine";
  const r = [typeof d.get, typeof d.set, d.get.call(1), Object.prototype.toString.call(o), Object.getOwnPropertyDescriptor(o, Symbol.toStringTag).writable];
  try { iterProto[Symbol.toStringTag] = "x"; } catch (e) { r.push(e.name); }
  try { d.set.call(1, "x"); } catch (e) { r.push(e.name); }
  return r;
}
