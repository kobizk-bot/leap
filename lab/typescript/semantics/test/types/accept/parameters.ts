export function dist({ x, y }: { x: number; y: number }): number {
  return x * x + y * y;
}

export function swapPair([a, b]: [number, string]): [string, number] {
  return [b, a];
}

export function firstOr([first = 0]: number[]): number {
  return first;
}

export function label(name: string, suffix: string = "!"): string {
  return name + suffix;
}

export function area({ w = 1, h = 1 }: { w?: number; h?: number }): number {
  const scale = 2;
  function twice(n: number): number {
    return n * scale;
  }
  return twice(w * h);
}

export function nested([[a, b], { c }]: [[number, number], { c: number }]): number {
  return a + b + c;
}

export function sumAll(first: number, ...rest: number[]): number {
  let total = first;
  for (const x of rest) {
    total += x;
  }
  return total;
}

export function callSpread(xs: number[], pair: [number, number]): number {
  return sumAll(0, ...xs) + sumAll(0, ...pair) + sumAll(1, 2, 3);
}
