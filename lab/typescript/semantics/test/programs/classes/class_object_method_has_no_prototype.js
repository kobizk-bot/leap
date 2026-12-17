class A { m() {} }
export function main() { const o = { f() {}, g: function () {} }; return [o.f.prototype, typeof o.g.prototype, A.prototype.m.prototype]; }
