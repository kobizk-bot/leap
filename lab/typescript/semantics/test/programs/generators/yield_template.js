function* g() { return `a${yield 1}b${yield 2}c`; }
export function main() { const it = g(); it.next(); it.next("X"); return it.next("Y"); }
