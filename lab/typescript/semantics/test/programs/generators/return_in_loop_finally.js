const log = [];
function* g() { for (const x of [1, 2, 3]) { try { yield x; } finally { log.push("f" + x); } } }
export function main() { const it = g(); it.next(); it.next(); it.return(0); return log; }
