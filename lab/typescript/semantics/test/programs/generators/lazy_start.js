let log = [];
function* g() { log.push("start"); yield 1; }
export function main() { const it = g(); log.push("created"); it.next(); return log; }
