async function f() { return 1; }
export function main() { const p = f(); return [p instanceof Promise, typeof p.then]; }
