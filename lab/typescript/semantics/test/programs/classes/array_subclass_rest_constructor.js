class List extends Array { constructor(...items) { super(); this.push(...items); } get first() { return this[0]; } }
export function main() { const l = new List(3, 4, 5); return [l.length, l.first, Array.isArray(l), l instanceof List]; }
