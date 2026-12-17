export function main() {
  const f = function () {};
  Object.seal(f);
  return Object.isFrozen(f);
}
