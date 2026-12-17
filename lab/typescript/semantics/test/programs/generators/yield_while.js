function* g() { let i = 0; while (i < 3) { yield i; i++; } do { yield "d"; } while (false); }
export function main() { return [...g()]; }
