export function main() { const o = { f() { return this === o; }, g: null }; let n = 0; return [o.f?.(), o.g?.(n = 1), n, o.h?.()]; }
