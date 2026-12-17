export function main() { let k, v; const out = []; for (const e of Object.entries({ a: 1, b: 2 })) { [k, v] = e; out.push(k + v); } return out; }
