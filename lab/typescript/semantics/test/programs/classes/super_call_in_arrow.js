class A { constructor(v) { this.v = v; } }
class B extends A { constructor() { const f = () => super(7); f(); this.w = this.v + 1; } }
export function main() { const b = new B(); return [b.v, b.w]; }
