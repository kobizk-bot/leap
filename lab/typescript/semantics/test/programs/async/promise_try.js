export async function main() { const a = await Promise.try((x, y) => x + y, 1, 2); try { await Promise.try(() => { throw "t"; }); } catch (e) { return [a, e]; } }
