const it2 = { i: 0, [Symbol.iterator]() { return this; }, next(v) { this.i++; return { value: [this.i, v], done: this.i > 2 }; } };
function* g() { return yield* it2; }
export function main() { const it = g(); return [it.next("a"), it.next("b"), it.next("c")]; }
