export function main() {
  const array = [1, 2, 3];
  const iterator = array.values();
  let inner;
  Object.defineProperty(array, 0, { get() { try { inner = iterator.next().value; } catch (e) { inner = e.name; } return 0; } });
  return [iterator.next().value, inner];
}
