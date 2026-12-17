class A { m() { return 1; } }
export function main() { const a = new A(); const b = new A(); return [a.m === b.m, a.m === A.prototype.m, A.prototype.constructor === A]; }
