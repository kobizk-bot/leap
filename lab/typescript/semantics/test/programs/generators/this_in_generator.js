function* g() { yield this.v; }
export function main() { return [...g.call({ v: 9 })]; }
