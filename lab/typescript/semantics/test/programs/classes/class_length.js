class A { constructor(a, b, c = 1) {} }
class B {}
class C extends A {}
export function main() { return [A.length, B.length, C.length]; }
