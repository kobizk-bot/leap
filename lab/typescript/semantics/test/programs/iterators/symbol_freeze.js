export function main() {
  const s = Symbol("f");
  const o = Object.freeze({ [s]: 1 });
  const r = [Object.isFrozen(o)];
  try { o[s] = 2; } catch (e) { r.push(e.name); }
  const p = { [s]: 1 };
  Object.preventExtensions(p);
  r.push(Object.isFrozen(p), Object.isSealed(Object.seal(p)), Object.getOwnPropertyDescriptor(p, s).configurable);
  return r;
}
