function* g(x = (() => { throw new TypeError("p"); })()) { yield x; }
export function main() { try { g(); return "no"; } catch (e) { return e instanceof TypeError; } }
