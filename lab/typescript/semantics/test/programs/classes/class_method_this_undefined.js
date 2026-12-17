class A { m() { return this; } }
export function main() { const f = new A().m; return f(); }
