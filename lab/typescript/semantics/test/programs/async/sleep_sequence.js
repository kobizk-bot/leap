const sleep = ms => new Promise(r => setTimeout(r, ms));
export async function main() { const log = []; const a = (async () => { await sleep(3); log.push("a"); })(); const b = (async () => { await sleep(1); log.push("b"); await sleep(5); log.push("b2"); })(); await Promise.all([a, b]); return log; }
