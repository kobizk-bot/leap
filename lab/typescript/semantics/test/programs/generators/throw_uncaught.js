function* g() { yield 1; yield 2; }
export function main() { const it = g(); it.next(); let r; try { it.throw(new RangeError("r")); } catch (e) { r = e.name; } return [r, it.next()]; }
