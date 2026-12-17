class A { static self() { return A; } }
export function main() { const original = A; A = null; return original.self() === original; }
