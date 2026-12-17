export function main() { const f = function again(x) { if (x) return again(false); return true; }; return f(true); }
