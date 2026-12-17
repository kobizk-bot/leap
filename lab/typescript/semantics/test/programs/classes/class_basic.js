class Point { constructor(x, y) { this.x = x; this.y = y; } sum() { return this.x + this.y; } }
export function main() { const p = new Point(2, 3); return [p.sum(), p.x, p.y]; }
