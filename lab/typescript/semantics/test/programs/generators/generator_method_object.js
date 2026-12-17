const o = { *items() { yield this.a; yield this.b; }, a: 1, b: 2 };
export function main() { return [...o.items()]; }
