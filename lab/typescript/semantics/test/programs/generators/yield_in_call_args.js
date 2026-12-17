function f(a, b) { return a + "-" + b; }
function* g() { return f(yield "a", yield "b"); }
export function main() { const it = g(); it.next(); it.next(1); return it.next(2); }
