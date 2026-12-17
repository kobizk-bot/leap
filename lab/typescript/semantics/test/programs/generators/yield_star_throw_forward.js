function* inner() { try { yield 1; } catch (e) { yield "inner caught " + e; } }
function* outer() { yield* inner(); yield "after"; }
export function main() { const it = outer(); it.next(); return [it.throw("e"), it.next(), it.next()]; }
