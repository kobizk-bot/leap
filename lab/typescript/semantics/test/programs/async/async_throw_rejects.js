async function f() { throw new TypeError("t"); }
export async function main() { try { await f(); } catch (e) { return e.constructor.name; } }
