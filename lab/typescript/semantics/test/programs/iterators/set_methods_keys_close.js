export function main() {
  const log = [];
  const like = { size: 1, has: () => false, keys() { let i = 0; return { next() { log.push("next"); return { value: i++, done: false }; }, return() { log.push("return"); return {}; } }; } };
  const s = new Set([0, 1]);
  return [s.isDisjointFrom(like), log, new Set([5, 6]).isSupersetOf(like), log];
}
