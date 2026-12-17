function* g() { yield* "hé"; }
export function main() { return [...g()]; }
