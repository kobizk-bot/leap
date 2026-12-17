export function evens(xs: readonly number[]): number[] {
  return xs.filter((x: number) => x % 2 === 0);
}

export function squares(xs: number[]): number[] {
  return xs.map((x: number) => x * x);
}

export function lengths(words: readonly string[]): number[] {
  return words.map((w: string, i: number) => w.length + i);
}

export function anyNegative(xs: readonly number[]): boolean {
  return xs.some((x: number) => x < 0);
}

export function allPositive(xs: readonly number[]): boolean {
  return xs.every((x: number) => x > 0);
}

export function firstBig(xs: readonly number[]): number | undefined {
  return xs.find((x: number) => x > 100);
}

export function indexOfBig(xs: readonly number[]): number {
  return xs.findIndex((x: number) => x > 100);
}

export function total(xs: readonly number[]): number {
  let sum = 0;
  xs.forEach((x: number) => {
    sum += x;
  });
  return sum;
}

export function collect<T>(xs: readonly T[], keep: (x: T) => boolean): T[] {
  const out: T[] = [];
  xs.forEach((x: T) => {
    if (keep(x)) out.push(x);
  });
  return out;
}

export function pairs<T, U>(xs: readonly T[], f: (x: T) => U): U[] {
  return xs.map(f);
}
