export function sumForOf(xs: number[]): number {
  let item: number = 0;
  let total: number = 0;
  for (item of xs) {
    total += item;
  }
  return total;
}

export function sumUntilZero(xs: number[]): number {
  let item: number = 0;
  let total: number = 0;
  for (item of xs) {
    if (item < 0) continue;
    if (item === 0) break;
    total += item;
  }
  return total;
}
