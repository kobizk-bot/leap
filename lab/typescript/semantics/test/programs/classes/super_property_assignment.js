class A {}
class B extends A { setIt() { super.x = 5; return [this.x, A.prototype.x]; } }
export function main() { return new B().setIt(); }
