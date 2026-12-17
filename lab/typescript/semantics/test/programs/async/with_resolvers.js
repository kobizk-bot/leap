export async function main() { const { promise, resolve } = Promise.withResolvers(); setTimeout(() => resolve("done"), 3); return await promise; }
