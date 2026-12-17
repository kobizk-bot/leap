export function main() {
  return [isFinite(null), isFinite("1"), isFinite(undefined), isFinite(Infinity)];
}
