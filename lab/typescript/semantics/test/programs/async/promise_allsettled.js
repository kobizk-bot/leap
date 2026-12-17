export async function main() { return await Promise.allSettled([1, Promise.reject("no"), Promise.resolve("yes")]); }
