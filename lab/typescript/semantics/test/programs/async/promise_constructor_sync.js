const log = [];
export function main() { new Promise(r => { log.push("executor"); r(); }); log.push("after"); return log; }
