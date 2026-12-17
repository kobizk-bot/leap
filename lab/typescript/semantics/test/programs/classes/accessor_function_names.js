class A { get x() { return 1; } set x(v) {} m() {} }
export function main() { const o = { get ["k" + 1]() { return 1; } }; return [A.prototype.m.name, typeof o.k1]; }
