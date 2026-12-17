export function swapPair(p: [number, string]): [string, number] {
  const [a, b] = p;
  return [b, a];
}

export function nested(xs: [[number, number], string]): number {
  const [[x, y], s] = xs;
  return x + y + s.length;
}

export function holes(t: [number, string, boolean]): boolean {
  const [, , third] = t;
  return third;
}

export function defaults(xs: number[]): number {
  const [a = 1, b = a + 1] = xs;
  return a + b;
}

export function point(p: { x: number; y: number }): number {
  const { x, y: why } = p;
  return x * why;
}

export function nestedObject(o: { pos: { x: number }; tags: string[] }): string {
  const { pos: { x }, tags: [first = "none", ...others] } = o;
  return first + x + others.length;
}

export function optionalField(o: { name?: string }): string {
  const { name = "anonymous" } = o;
  return name;
}

export function pairs(ps: [string, number][]): number {
  let total = 0;
  for (const [name, n = 0] of ps) total += name.length + n;
  return total;
}

export function points(ps: { x: number; y: number }[]): number {
  let total = 0;
  for (const { x, y } of ps) total += x * y;
  return total;
}
