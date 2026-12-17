export async function main() { return await Promise.race([Promise.resolve("a"), "b"]); }
