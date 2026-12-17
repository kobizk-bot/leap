const log = [];
export async function main() { const t = setTimeout(() => log.push("no"), 1); setTimeout(() => log.push("yes"), 1); clearTimeout(t); clearTimeout(undefined); await new Promise(r => setTimeout(r, 5)); return log; }
