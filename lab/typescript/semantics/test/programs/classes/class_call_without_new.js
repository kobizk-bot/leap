class A {}
export function main() { try { A(); return "no error"; } catch (e) { return e.name; } }
