class A {}
class B extends A { constructor() { return { custom: true }; } }
export function main() { const b = new B(); return [b.custom, b instanceof B]; }
