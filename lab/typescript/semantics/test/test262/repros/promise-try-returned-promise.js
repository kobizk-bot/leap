export function main() {
  const sentinel = Promise.resolve();
  return Promise.try(() => sentinel) === sentinel;
}
