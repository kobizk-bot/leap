const log = [];
function* g() { try { try { yield 1; } finally { log.push("inner"); } } catch (e) { log.push("catch " + e); } finally { log.push("outer"); } }
export function main() { const it = g(); it.next(); const r = it.throw("t"); return [r, log]; }
