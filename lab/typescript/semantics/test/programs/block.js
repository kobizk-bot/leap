export function main() { let x = false; { let x = true; if (!x) return false; } return x; }
