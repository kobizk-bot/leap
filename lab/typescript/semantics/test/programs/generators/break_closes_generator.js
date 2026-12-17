const log = [];
function* g() { try { yield 1; yield 2; } finally { log.push("finally"); } }
export function main() { for (const x of g()) { log.push(x); break; } return log; }
