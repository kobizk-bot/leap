export function main() { const o = { a: { b: null }, c: { b: { d: 4 } } }; return [o.a.b?.d, o.c.b?.d, o.x?.b.d]; }
