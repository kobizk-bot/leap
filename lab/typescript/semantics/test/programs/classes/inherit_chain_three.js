class A { a() { return "a"; } who() { return "A"; } }
class B extends A { b() { return "b"; } who() { return "B" + super.who(); } }
class C extends B { c() { return "c"; } who() { return "C" + super.who(); } }
export function main() { const c = new C(); return [c.a() + c.b() + c.c(), c.who(), c instanceof A, c instanceof B, new B() instanceof C]; }
