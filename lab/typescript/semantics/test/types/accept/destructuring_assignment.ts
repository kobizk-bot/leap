export function swap(p: [number, number]): number {
  let a = 0;
  let b = 0;
  [a, b] = p;
  [a, b] = [b, a];
  return a - b;
}

export function fields(o: { x: number; y: string }): string {
  let x = 0;
  let label = "";
  ({ x, y: label } = o);
  return label + x;
}

export function nestedDefaults(xs: [number, [string, boolean]], ys: number[]): string {
  let n = 0;
  let s = "";
  let flag = false;
  let first = 0;
  let rest: number[] = [];
  [n, [s, flag]] = xs;
  [first = -1, , ...rest] = ys;
  return s + n + flag + first + rest.length;
}

export function store(o: { x: number; y: string }, a: number[], p: [number, number, string]): number {
  for (let i = 0; i < a.length; i++) {
    [o.x, a[i], o.y] = p;
  }
  return o.x;
}

export function placeFields(t: [number, string], src: { a: number; b: string }): string {
  ({ a: t[0], b: t[1] } = src);
  return t[1] + t[0];
}

export function withDefaults(o: { x: number }, xs: number[]): number {
  [o.x = -1] = xs;
  return o.x;
}

export function restPlace(o: { xs: number[] }, p: number[]): number {
  [, ...o.xs] = p;
  return o.xs.length;
}

export function nested(o: { x: number; y: number }, ps: [[number, number], number]): number {
  [[o.x, o.y = 2], o.y] = ps;
  return o.x + o.y;
}
