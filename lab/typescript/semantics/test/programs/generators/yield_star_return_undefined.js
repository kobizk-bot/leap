const iterable = { [Symbol.iterator]() { return { next() { return { value: 1, done: false }; } }; } };
function* g() { try { yield* iterable; } finally { } }
export function main() { const it = g(); it.next(); return it.return(6); }
