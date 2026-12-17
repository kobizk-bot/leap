export function sum(xs: readonly number[]): number {
  let acc = 0;
  for (let i = 0; i < xs.length; i++) {
    acc += xs[i];
  }
  return acc;
}

export function squares(n: number): number[] {
  const out: number[] = [];
  for (let i = 0; i < n; i++) out.push(i * i);
  return out;
}

export function concat(a: number[], b: number[]): number[] {
  return [...a, ...b];
}

export function total(xss: readonly (readonly number[])[]): number {
  let t = 0;
  for (const xs of xss) t += sum(xs);
  return t;
}

export function firstOr(xs: number[], d: number): number {
  if (xs.length > 0) return xs[0];
  return d;
}

export function maybeFirst(xs: number[]): number | undefined {
  return xs[0];
}

export function reverse(xs: number[]): number[] {
  const out: number[] = [];
  let i = xs.length;
  while (i > 0) {
    i--;
    const x: number | undefined = xs[i];
    if (x !== undefined) out.push(x);
  }
  return out;
}

export function pair(): [number, string] {
  const p: [number, string] = [1, "a"];
  p[0] = 2;
  return p;
}

export function asView(xs: number[]): readonly (number | string)[] {
  return xs;
}
