export function main() { let n = 0; const o = { a: 1, get b() { n = n + 1; return "got" + n; } }; return [JSON.stringify(o), n]; }
