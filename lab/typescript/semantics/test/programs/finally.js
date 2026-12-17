export function main() { let x = false; try { x = true; } finally { x = !x; } return x; }
