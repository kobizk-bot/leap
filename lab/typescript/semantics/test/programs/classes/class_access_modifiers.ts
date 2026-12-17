class Counter { public value = 1; private step = 2; protected add(): void { this.value += this.step; } public next(): number { this.add(); return this.value; } }
export function main() { return new Counter().next(); }
