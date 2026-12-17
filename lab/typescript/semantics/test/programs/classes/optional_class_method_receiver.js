class Counter { value = 10; add(n) { return this.value + n; } }
export function main() { const c = new Counter(); return [c?.add(2), c.add?.(3), c?.add?.(4)]; }
