export function main() { let x = false; try { throw null; } catch (e) { x = e === null; } finally { x = !x; } return x; }
