function* g() { yield 1; }
g.prototype = null;
export function main() { const it = g(); return [Object.getPrototypeOf(it) === Object.getPrototypeOf(function*(){}.prototype), it.next()]; }
