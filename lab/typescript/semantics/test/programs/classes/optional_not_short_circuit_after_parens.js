export function main() { const a = null; try { (a?.b).c; return "no error"; } catch (e) { return e.name; } }
