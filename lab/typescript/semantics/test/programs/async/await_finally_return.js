async function f() { try { return "try"; } finally { await null; } }
export async function main() { return await f(); }
