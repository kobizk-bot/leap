export async function main() { try { await Promise.resolve(1).finally(() => { throw "fin"; }); } catch (e) { return e; } }
