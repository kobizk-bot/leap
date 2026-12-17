class Point { readonly x: number; public readonly y = 2; constructor(x: number) { this.x = x; } }
export function main() { const p = new Point(1); return [p.x, p.y]; }
