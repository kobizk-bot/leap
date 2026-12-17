class A { constructor(x, y) { this.s = x + y; } }
class B extends A {}
class C extends B {}
export function main() { return [new B(1, 2).s, new C(3, 4).s]; }
