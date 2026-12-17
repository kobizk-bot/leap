const log = [];
function* inner() { try { yield 1; yield 2; } finally { log.push("inner finally"); } }
function* outer() { try { yield* inner(); } finally { log.push("outer finally"); } }
export function main() { const it = outer(); it.next(); return [it.return(8), log]; }
