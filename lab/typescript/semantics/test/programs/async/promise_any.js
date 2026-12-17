export async function main() { return await Promise.any([Promise.reject(1), Promise.resolve(2), 3]); }
