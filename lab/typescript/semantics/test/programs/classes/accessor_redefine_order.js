export function main() { const o = { a: 1, get a() { return 2; }, b: 3 }; const p = { get a() { return 2; }, a: 1 }; return [o.a, p.a, { ...o }, { ...p }]; }
