function* g() { try { yield 1; } finally { yield "f"; yield "g"; } }
export function main() { const it = g(); it.next(); return [it.return(3), it.next(), it.next(), it.next()]; }
