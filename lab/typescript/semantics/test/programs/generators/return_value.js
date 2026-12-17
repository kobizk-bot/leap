function* g() { yield 1; return 7; }
export function main() { const it = g(); return [it.next(), it.next(), it.next()]; }
