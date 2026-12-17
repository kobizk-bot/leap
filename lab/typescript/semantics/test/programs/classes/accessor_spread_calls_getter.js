let calls = 0;
const src = { get a() { calls = calls + 1; return calls; }, b: 2 };
export function main() { const c = { ...src }; return [c.a, c.b, calls, { ...c }]; }
