export function main() {
  const hints = [];
  const o = { [Symbol.toPrimitive](hint) { hints.push(hint); return hint === "number" ? 42 : "str"; } };
  const r = [+o, `${o}`, o + "", o == "str", o < 50, String(o), [o].join(), Object.keys({ [o]: 1 })];
  return [r, hints];
}
