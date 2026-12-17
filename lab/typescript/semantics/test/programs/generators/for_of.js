function* range(n) { for (let i = 0; i < n; i++) yield i; }
export function main() { const out = []; for (const x of range(5)) out.push(x * x); return out; }
