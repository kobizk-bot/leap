export async function main() { return await Promise.all([1, Promise.resolve(2), new Promise(r => setTimeout(() => r(3), 5))]); }
