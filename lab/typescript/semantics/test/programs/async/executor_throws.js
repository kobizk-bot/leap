export async function main() { const p = new Promise(() => { throw new SyntaxError("s"); }); try { await p; } catch (e) { return e.name; } }
