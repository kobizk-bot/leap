class A { v() { return 10; } }
class B extends A { v() { const f = () => super.v() + 1; return f(); } }
export function main() { return new B().v(); }
