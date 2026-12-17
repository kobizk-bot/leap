export function main() {
  const array = [1, 2, 3];
  Object.defineProperty(array, 1, { get() { throw 0; } });
  const iterator = array.values();
  iterator.next();
  try { iterator.next(); } catch {}
  return iterator.next();
}
