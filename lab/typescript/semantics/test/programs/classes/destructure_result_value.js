export function main() { let a; const src = [1, 2]; const r = ([a] = src); return [r === src, a]; }
