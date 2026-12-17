export function main() { try { new A(); return "no error"; } catch (e) { return e.name; } class A {} }
