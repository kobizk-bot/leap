function* g() { const x = yield; return x; }
export function main() { const it = g(); return [it.next(), it.next()]; }
