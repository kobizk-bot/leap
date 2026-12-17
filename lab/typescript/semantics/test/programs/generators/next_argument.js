function* g() { const a = yield 1; const b = yield a + 1; return a * b; }
export function main() { const it = g(); return [it.next(10).value, it.next(3).value, it.next(4)]; }
