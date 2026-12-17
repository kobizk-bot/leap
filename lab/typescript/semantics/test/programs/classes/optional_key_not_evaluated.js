export function main() { let n = 0; const o = undefined; o?.[n = n + 1]; const p = {}; p?.[n = n + 10]; return n; }
