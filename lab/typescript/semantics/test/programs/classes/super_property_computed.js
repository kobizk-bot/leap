class A { m1() { return 1; } m2() { return 2; } }
class B extends A { pick(i) { return super["m" + i](); } }
export function main() { const b = new B(); return [b.pick(1), b.pick(2)]; }
