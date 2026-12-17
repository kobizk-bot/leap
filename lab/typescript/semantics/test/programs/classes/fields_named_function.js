class A { f = function () {}; g = () => 1; static h = class {}; }
export function main() { const a = new A(); return [a.f.name, a.g.name, A.h.name]; }
