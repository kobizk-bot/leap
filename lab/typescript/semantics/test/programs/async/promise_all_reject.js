export async function main() { try { await Promise.all([1, Promise.reject("bad"), 3]); } catch (e) { return e; } }
