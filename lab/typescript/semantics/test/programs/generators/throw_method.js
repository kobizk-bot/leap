function* g() { try { yield 1; } catch (e) { yield "caught " + e; } }
export function main() { const it = g(); it.next(); return [it.throw("x"), it.next()]; }
