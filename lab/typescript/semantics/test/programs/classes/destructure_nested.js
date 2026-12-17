export function main() { let a, b, c; const o = {}; [a, [b, { c, d: o.d }]] = [1, [2, { c: 3, d: 4 }]]; return [a, b, c, o.d]; }
