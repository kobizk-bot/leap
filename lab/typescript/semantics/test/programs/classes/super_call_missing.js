class A {}
class B extends A { constructor() {} }
export function main() { try { new B(); return "no error"; } catch (e) { return e.name; } }
