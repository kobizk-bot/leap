export function main() { const o = {}; [o.first, ...o.rest] = [1, 2, 3]; let r; ({ a: o.a, ...o.others } = { a: 1, b: 2, c: 3 }); return [o.first, o.rest, o.a, o.others]; }
