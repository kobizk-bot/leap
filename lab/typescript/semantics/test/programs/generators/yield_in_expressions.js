function* g() { const a = (yield 1) + (yield 2); const o = { x: yield 3, y: [yield 4] }; return [a, o]; }
export function main() { const it = g(); it.next(); it.next(10); it.next(20); it.next("x"); return it.next("y"); }
