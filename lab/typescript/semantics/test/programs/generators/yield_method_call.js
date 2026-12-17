function* g() { const o = { m(x) { return this.k + x; }, k: 5 }; return o.m(yield 1); }
export function main() { const it = g(); it.next(); return it.next(2); }
