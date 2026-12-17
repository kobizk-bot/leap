const log = [];
const thenable = { then(res) { log.push("then called"); res(42); } };
export async function main() { log.push("before"); const v = await thenable; log.push(v); return log; }
