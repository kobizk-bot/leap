export function main() { let n = 0; const get = () => { n = n + 1; return { v: n }; }; const r = get()?.v; return [r, n]; }
