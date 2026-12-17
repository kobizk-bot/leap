export function main() {
  const r = [];
  for (const m of [1, {}, () => ({}), () => [1]]) {
    try { +{ [Symbol.toPrimitive]: m }; r.push("ok"); } catch (e) { r.push(e.name); }
  }
  r.push(+{ [Symbol.toPrimitive]: undefined, valueOf: () => 7 }, +{ [Symbol.toPrimitive]: null, valueOf: () => 8 });
  return r;
}
