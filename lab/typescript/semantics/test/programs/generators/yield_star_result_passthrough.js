const res = { value: 5, done: false, extra: 1 };
const iterable = { [Symbol.iterator]() { return { next() { return res; } }; } };
function* g() { yield* iterable; }
export function main() { const r = g().next(); return [r === res, r.extra]; }
