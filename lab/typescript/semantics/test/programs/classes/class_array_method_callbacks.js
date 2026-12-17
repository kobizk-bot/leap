class Counter { constructor() { this.n = 0; } add(xs) { xs.forEach(x => { this.n += x; }); return this.n; } }
export function main() { return [new Counter().add([1, 2, 3]), [1, 2].map(x => new Counter().add([x, x]))]; }
