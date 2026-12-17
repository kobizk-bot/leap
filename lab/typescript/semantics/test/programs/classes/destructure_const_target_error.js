export function main() { const c = 1; let a; try { [a, c] = [1, 2]; return "no error"; } catch (e) { return [e.name, a]; } }
