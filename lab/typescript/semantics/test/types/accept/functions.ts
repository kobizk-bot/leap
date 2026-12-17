export function apply(f: (x: number) => number, x: number): number {
  return f(x);
}

export function twice(x: number): number {
  return apply((y: number) => y * 2, x);
}

export function contravariant(): number {
  const f: (x: 0 | 1) => number = (x: number) => x + 1;
  return f(1);
}

export function identity<T>(x: T): T {
  return x;
}

export function first<T>(xs: readonly T[]): T | undefined {
  return xs[0];
}

export function useGenerics(): number {
  const n = identity(5);
  const m = first([1, 2, 3]);
  return m === undefined ? n : n + m;
}

export function makeAdder(k: number): (x: number) => number {
  return (x: number) => x + k;
}

export function counterClosure(): number {
  let count = 0;
  const bump = () => { count++; };
  bump();
  bump();
  return count;
}

export function fact(n: number): number {
  return n <= 1 ? 1 : n * fact(n - 1);
}

export function optional(a: number, b?: number): number {
  return b === undefined ? a : a + b;
}

export function withDefault(a: number, b = 10): number {
  return a + b;
}

export function variadic(...xs: number[]): number {
  return Math.max(...xs);
}

export function adder(n: number): (x: number) => number {
  return (x: number): number => x + n;
}

export function callees(flag: boolean, x: number): number {
  const inc = (y: number): number => y + 1;
  const dec = (y: number): number => y - 1;
  const iife = ((y: number): number => y * 2)(x);
  return adder(1)(x) + (flag ? inc : dec)(x) + iife;
}
