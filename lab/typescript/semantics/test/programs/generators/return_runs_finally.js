const log = [];
function* g() { try { yield 1; yield 2; } finally { log.push("cleanup"); } }
export function main() { const it = g(); it.next(); const r = it.return(3); return [r, log]; }
