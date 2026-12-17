class A { static make(v) { return new A(v); } constructor(v) { this.v = v; } static twice(x) { return this.make(x * 2).v; } }
export function main() { return [A.make(3).v, A.twice(4)]; }
