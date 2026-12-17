class A { base() { return 5; } }
class B extends A { v = super.base() + 1; }
export function main() { return new B().v; }
