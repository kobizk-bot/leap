class Cache { calls = 0; cached; get value() { if (this.cached === undefined) { this.calls++; this.cached = 42; } return this.cached; } }
export function main() { const c = new Cache(); return [c.value, c.value, c.calls]; }
