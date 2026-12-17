class A { x = 1; m() {} get g() { return 2; } static s() {} }
export function main() { const a = new A(); return [Object.keys(a), Object.keys(A.prototype), Object.keys(A), Object.getPrototypeOf(A) === Function.prototype]; }
