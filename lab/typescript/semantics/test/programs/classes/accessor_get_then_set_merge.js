export function main() { let s = 0; const o = { get x() { return s; }, y: 1, set x(v) { s = v; } }; o.x = 5; return [o.x, s]; }
