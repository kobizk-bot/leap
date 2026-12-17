function* g() { return (yield 0) ? yield "t" : yield "f"; }
export function main() { const it = g(); it.next(); return [it.next(false), it.next("z")]; }
