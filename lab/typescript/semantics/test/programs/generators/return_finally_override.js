function* g() { try { yield 1; } finally { return "fin"; } }
export function main() { const it = g(); it.next(); return [it.return(3), it.next()]; }
