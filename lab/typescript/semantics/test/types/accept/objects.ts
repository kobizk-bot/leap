interface Point { x: number; y: number }
interface Named { readonly name: string }

export function norm1(p: Point): number {
  return Math.abs(p.x) + Math.abs(p.y);
}

export function move(p: Point, dx: number): void {
  p.x = p.x + dx;
}

export function label(n: Named): string {
  return n.name;
}

export function point3(): number {
  const p = { x: 1, y: 2, z: 3 };
  return norm1(p);
}

export function readonlyView(): Named {
  const n: { readonly name: "fixed" } = { name: "fixed" };
  return n;
}

interface Options { verbose?: boolean; depth: number }

export function depth(o: Options): number {
  if (o.verbose) return o.depth + 1;
  return o.depth;
}

export function defaults(): Options {
  return { depth: 3 };
}

interface Counter { count: number; inc(this: { count: number }, by: number): number }

export function counter(): number {
  const c: Counter = {
    count: 0,
    inc(this: { count: number }, by: number): number {
      this.count += by;
      return this.count;
    },
  };
  c.inc(2);
  return c.inc(3);
}

export function destructure(p: Point): number {
  const { x, y } = p;
  return x * y;
}
