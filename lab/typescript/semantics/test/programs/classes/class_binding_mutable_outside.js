class A {}
export function main() { const old = A; A = 5; return [A, typeof old]; }
