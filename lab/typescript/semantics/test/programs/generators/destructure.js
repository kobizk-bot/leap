function* g() { yield 1; yield 2; yield 3; yield 4; }
export function main() { const [a, , b, ...rest] = g(); return [a, b, rest]; }
