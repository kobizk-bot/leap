function* fib() { let [a, b] = [0, 1]; for (;;) { yield a; [a, b] = [b, a + b]; } }
export function main() { const out = []; for (const x of fib()) { if (x > 50) break; out.push(x); } return out; }
