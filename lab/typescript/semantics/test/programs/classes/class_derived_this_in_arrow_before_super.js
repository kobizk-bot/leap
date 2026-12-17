class A {}
class B extends A { constructor() { const f = () => this; let r; try { f(); r = "no error"; } catch (e) { r = e.name; } super(); this.r = r; this.same = f() === this; } }
export function main() { const b = new B(); return [b.r, b.same]; }
