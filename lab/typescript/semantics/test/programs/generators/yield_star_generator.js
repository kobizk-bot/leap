function* inner() { const x = yield 1; yield x; return "r"; }
function* outer() { const v = yield* inner(); yield v; }
export function main() { const it = outer(); return [it.next(), it.next("x"), it.next(), it.next()]; }
