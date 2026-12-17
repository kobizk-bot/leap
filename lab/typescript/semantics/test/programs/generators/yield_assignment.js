function* g() { let x; x = yield 1; let y = 1; y += yield 2; const o = {}; o.p = yield 3; return [x, y, o]; }
export function main() { const it = g(); it.next(); it.next("a"); it.next(4); return it.next("q"); }
