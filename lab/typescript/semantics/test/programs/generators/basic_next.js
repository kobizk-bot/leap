function* g() { yield 1; yield 2; }
export function main() { const it = g(); return [it.next(), it.next(), it.next(), it.next()]; }
