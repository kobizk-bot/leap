export async function main() { const p = new Promise((res, rej) => { res(1); res(2); rej(3); }); return await p; }
