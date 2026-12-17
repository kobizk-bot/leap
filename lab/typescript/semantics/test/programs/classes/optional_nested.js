export function main() { const o = { a: null, b: { c: { d: 5 } } }; return [o?.a?.c?.d, o?.b?.c?.d, o.b?.x?.y]; }
