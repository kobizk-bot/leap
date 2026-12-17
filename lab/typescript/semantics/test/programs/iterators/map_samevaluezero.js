export function main() {
  const m = new Map([[NaN, "nan"], [0, "zero"]]);
  m.set(-0, "negzero");
  const k = [...m.keys()];
  return [m.get(NaN), m.get(-0), m.get(+0), m.size, Object.is(k[1], -0), 1 / k[1], m.has("0")];
}
