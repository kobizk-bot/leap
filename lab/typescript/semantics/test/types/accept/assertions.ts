// Type assertions are up-casts of an expression's type, narrowed by the flow facts; `any` is
// `unknown`.
export function widen(xs: number[]): readonly number[] {
  return xs as readonly number[];
}

export function narrowed(x: number | string): number {
  if (typeof x === "number") return (x as number) + 1;
  return 0;
}

export function first(xs: number[]): number {
  const v: number | undefined = xs[0];
  if (v === undefined) return 0;
  return v! + 1;
}

export function empty(): number[] {
  const xs = [] as number[];
  xs.push(1);
  return xs;
}

export function describe(x: any): string {
  return typeof x === "string" ? x : "other";
}
