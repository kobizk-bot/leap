type Shape =
  | { kind: "circle"; radius: number }
  | { kind: "square"; side: number };

export function area(s: Shape): number {
  switch (s.kind) {
    case "circle":
      return 3 * s.radius * s.radius;
    case "square":
      return s.side * s.side;
  }
}

export function perimeter(s: Shape): number {
  if (s.kind === "circle") return 6 * s.radius;
  return 4 * s.side;
}

export function describe(x: number | string | undefined): string {
  if (x === undefined) return "nothing";
  if (typeof x === "number") return `number ${x + 1}`;
  return x + "!";
}

export function orZero(x: number | null): number {
  return x ?? 0;
}

export function truthy(x: string | undefined): string {
  if (x) return x;
  return "";
}

export function sign(x: number): -1 | 0 | 1 {
  if (x < 0) return -1;
  if (x > 0) return 1;
  return 0;
}
