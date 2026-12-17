const log = [];
async function f() { log.push("in f"); await null; log.push("after await"); }
export async function main() { f(); log.push("after call"); await null; await null; return log; }
