class A {}
class B extends A {}
export function main() { const b = new B(); return [b instanceof B, b instanceof A, B.prototype instanceof A, b.constructor === B]; }
