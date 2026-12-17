class A { m() { return "A"; } }
class B extends A { m() { return "B" + super.m(); } }
class C { m() { return "C"; } }
export function main() { const f = B.prototype.m; const c = new C(); c.m2 = f; return c.m2(); }
