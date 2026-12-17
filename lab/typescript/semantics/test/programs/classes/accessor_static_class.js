let hidden = 1;
class A { static get v() { return hidden; } static set v(x) { hidden = x + 1; } }
class B extends A {}
export function main() { B.v = 10; return [A.v, B.v, hidden]; }
