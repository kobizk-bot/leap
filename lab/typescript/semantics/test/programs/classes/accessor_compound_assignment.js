export function main() { const log = []; const o = { get v() { log[log.length] = "get"; return 1; }, set v(x) { log[log.length] = "set" + x; } }; o.v += 5; o.v++; return log; }
