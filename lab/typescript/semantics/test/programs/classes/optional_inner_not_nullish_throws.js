export function main() { const o = { a: {} }; try { return o?.a.b.c; } catch (e) { return e.name; } }
