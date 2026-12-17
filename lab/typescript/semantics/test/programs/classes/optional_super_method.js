class A { m() { return "A"; } }
class B extends A { m() { return super.m?.() + "B"; } n() { return super.missing?.(); } }
export function main() { return [new B().m(), new B().n()]; }
