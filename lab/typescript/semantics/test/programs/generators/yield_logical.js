function* g() { const a = (yield 1) || (yield 2); const b = (yield 3) && (yield 4); return [a, b]; }
export function main() { const it = g(); const r = [it.next(), it.next(0), it.next("v"), it.next(0)]; return r; }
