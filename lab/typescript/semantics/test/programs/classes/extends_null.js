class A extends null {}
export function main() { let r; try { new A(); r = "no error"; } catch (e) { r = e.name; } return [A.prototype.toString, A.prototype instanceof A, r]; }
