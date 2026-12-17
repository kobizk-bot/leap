export function main() { const o = { v: 3, m() { return this.v; } }; return [o?.m(), o.m?.(), o?.["m"](), (o?.m)()]; }
