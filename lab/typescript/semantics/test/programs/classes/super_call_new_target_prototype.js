class A { constructor() { this.proto = this instanceof B; } hello() { return "hi"; } }
class B extends A { hello() { return "B " + super.hello(); } }
export function main() { const b = new B(); return [b.proto, b.hello()]; }
