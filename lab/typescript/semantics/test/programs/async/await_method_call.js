export async function main() { const arr = await Promise.resolve([3, 1, 2]); return (await Promise.resolve(arr)).sort(); }
