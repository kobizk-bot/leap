class Stack extends Array { top() { return this[this.length - 1]; } }
export function main() { const s = new Stack(); s.push(1, 2, 3); return [s.length, s.top(), s instanceof Stack, Array.isArray(s)]; }
