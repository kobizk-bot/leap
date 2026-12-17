class A extends Object { constructor() { super(); this.v = 1; } }
export function main() { const a = new A(); return [a.v, a instanceof A, Object.getPrototypeOf(a) === A.prototype]; }
