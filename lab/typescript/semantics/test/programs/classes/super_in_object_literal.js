export function main() { const o = { m() { return [super.nothing, typeof super.m]; }, get g() { return super.nothing2; } }; return [o.m(), o.g]; }
