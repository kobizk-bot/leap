const log = [];
export async function main() { const v = await Promise.resolve(1).finally(() => { log.push("f"); return 99; }); return [v, log]; }
