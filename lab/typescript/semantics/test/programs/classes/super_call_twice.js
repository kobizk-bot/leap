let count = 0;
class A { constructor() { count = count + 1; } }
class B extends A { constructor() { super(); try { super(); } catch (e) { this.e = e.name; } } }
export function main() { const b = new B(); return [b.e, count]; }
