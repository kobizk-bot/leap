export function main() {
  const a = {}; return [Object.is(NaN, NaN), Object.is(0, -0), Object.is(-0, -0), Object.is(a, a), Object.is({}, {}), Object.is(), Object.is(null, undefined)];
}
