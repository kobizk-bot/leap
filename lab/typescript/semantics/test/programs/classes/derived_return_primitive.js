class A {}
class B extends A { constructor() { super(); return 1; } }
export function main() { try { new B(); return "no error"; } catch (e) { return e.name; } }
