export async function main() { let s = 0; for (let i = 0; i < 5; i++) s += await i; return s; }
