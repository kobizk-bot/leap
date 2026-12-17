const log = [];
const iterable = { [Symbol.iterator]() { return { next() { return { value: 1, done: false }; }, return() { log.push("closed"); return {}; } }; } };
function* g() { yield* iterable; }
export function main() { const it = g(); it.next(); try { it.throw("x"); } catch (e) { log.push(e.constructor.name); } return log; }
