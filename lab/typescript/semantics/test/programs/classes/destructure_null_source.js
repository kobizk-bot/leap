export function main() { let a; try { ({ a } = null); return "no error"; } catch (e) { return e.name; } }
