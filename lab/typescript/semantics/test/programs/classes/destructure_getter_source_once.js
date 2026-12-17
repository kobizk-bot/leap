export function main() { let n = 0; const src = { get v() { n = n + 1; return n; } }; let a, b; ({ v: a, v: b } = src); return [a, b, n]; }
