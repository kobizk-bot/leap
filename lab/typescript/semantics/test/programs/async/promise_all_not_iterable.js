export async function main() { try { await Promise.all(5); } catch (e) { return e.constructor.name; } }
