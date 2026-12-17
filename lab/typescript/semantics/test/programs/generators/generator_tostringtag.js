function* g() {}
export function main() { return [Object.prototype.toString.call(g()), Object.prototype.toString.call(g)]; }
