export function main() {
  try { for (const x of { [Symbol.iterator]() { return 1; } }) {} } catch (e) { return e instanceof TypeError; }
  return false;
}
