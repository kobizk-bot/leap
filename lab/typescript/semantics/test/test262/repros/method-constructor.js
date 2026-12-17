export function main() {
  const method = { m() {} }.m;
  let result = 'constructed';
  try { new method(); } catch (error) { result = error.name; }
  return [method.prototype !== undefined, result];
}
