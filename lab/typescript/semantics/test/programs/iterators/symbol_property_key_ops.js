export function main() {
  const s = Symbol("k");
  const o = { [s]: 1 };
  return [s in o, Symbol("k") in o, o.hasOwnProperty(s), Object.hasOwn(o, s), o.propertyIsEnumerable(s), o[s], ({})[s]];
}
