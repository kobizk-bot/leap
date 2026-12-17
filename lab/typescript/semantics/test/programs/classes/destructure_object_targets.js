export function main() { let a, b; const c = {}; ({ a, b: c.d, e: b = 9 } = { a: 1, b: 2 }); return [a, b, c.d]; }
