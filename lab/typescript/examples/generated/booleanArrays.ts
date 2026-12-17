export function booleanCopy(xs: boolean[]): boolean[] {
  const out: boolean[] = [];
  let i = 0;
  while (i < xs.length) {
    out.push(xs[i]);
    i += 1;
  }
  return out;
}

export function countTrue(xs: boolean[]): number {
  let item = false;
  let count = 0;
  for (item of xs) {
    if (item) count += 1;
  }
  return count;
}
