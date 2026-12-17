export async function main() { let res; const p = new Promise(r => { res = r; }); res(p); try { await p; } catch (e) { return e.constructor.name; } }
