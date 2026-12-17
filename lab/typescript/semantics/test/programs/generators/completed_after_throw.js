function* g() { yield 1; throw new Error("boom"); }
export function main() { const it = g(); it.next(); try { it.next(); } catch (e) { } return [it.next(), it.return(4)]; }
