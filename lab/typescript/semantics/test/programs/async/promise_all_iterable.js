function* g() { yield 1; yield Promise.resolve(2); }
export async function main() { return await Promise.all(g()); }
