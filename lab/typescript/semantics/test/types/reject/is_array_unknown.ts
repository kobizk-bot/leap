// expect: 4:12: property 'length' does not exist on type 'unknown'
export function size(x: unknown): number {
  if (Array.isArray(x)) {
    return x.length;
  }
  return 0;
}
