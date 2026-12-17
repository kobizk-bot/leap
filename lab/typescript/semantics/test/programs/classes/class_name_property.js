class A {}
const B = class {};
const C = class Named {};
let D; D = class {};
const o = { E: class {} };
export function main() { return [A.name, B.name, C.name, D.name, o.E.name, (class {}).name]; }
