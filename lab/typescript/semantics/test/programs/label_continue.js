export function main() { let x = true; outer: while (x) { x = false; while (true) { continue outer; } } return x; }
