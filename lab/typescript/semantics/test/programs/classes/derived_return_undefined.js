class A { constructor() { this.a = 1; } }
class B extends A { constructor() { super(); return undefined; } }
export function main() { return new B().a; }
