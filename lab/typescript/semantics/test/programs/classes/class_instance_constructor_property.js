class A { constructor() { this.c = this.constructor === A; } }
class B extends A {}
export function main() { return [new A().c, new B().c, new B().constructor === B]; }
