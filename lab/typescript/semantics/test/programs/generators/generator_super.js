class A { *g() { yield "A"; } }
class B extends A { *g() { yield* super.g(); yield "B"; } }
export function main() { return [...new B().g()]; }
