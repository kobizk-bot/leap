export async function main() { return await Promise.race([new Promise(r => setTimeout(() => r("slow"), 10)), new Promise(r => setTimeout(() => r("fast"), 1))]); }
