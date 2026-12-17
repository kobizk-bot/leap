class A {}
const B = class {};
export function main() { return [typeof A, typeof B, typeof new A()]; }
