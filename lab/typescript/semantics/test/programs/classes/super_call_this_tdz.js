class A {}
class B extends A { constructor() { let r; try { this.x = 1; r = "no error"; } catch (e) { r = e.name; } super(); this.r = r; } }
export function main() { return new B().r; }
