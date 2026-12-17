const log = [];
function* inner() { try { yield 1; yield 2; } finally { log.push("closed"); } }
function* g() { for (const x of inner()) { yield x; } }
export function main() { const it = g(); it.next(); it.return(); return log; }
