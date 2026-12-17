export function main() { try { class A extends A {} return "no error"; } catch (e) { return e.name; } }
