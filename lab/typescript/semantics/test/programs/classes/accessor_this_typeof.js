export function main() { const o = { get self() { return typeof this; } }; const c = class { get t() { return this; } }; return [o.self, typeof new c().t]; }
