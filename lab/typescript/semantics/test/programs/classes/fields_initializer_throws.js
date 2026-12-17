class A { a = 1; b = (() => { throw "boom"; })(); c = 3; }
export function main() { try { new A(); return "no error"; } catch (e) { return e; } }
