// expect: 3:4: the index may be out of bounds; write elements within 'a.length' or use push
export function setAt(a: number[], i: number, p: [number]): number {
  [a[i]] = p;
  return a.length;
}
