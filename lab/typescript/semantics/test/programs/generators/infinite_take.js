function* nat() { let n = 0; while (true) yield n++; }
function* take(it, k) { for (const x of it) { if (k-- <= 0) return; yield x; } }
export function main() { return [...take(nat(), 5)]; }
