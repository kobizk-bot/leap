function* g() { yield 0; yield* [1, 2]; yield 3; }
export function main() { return [...g()]; }
