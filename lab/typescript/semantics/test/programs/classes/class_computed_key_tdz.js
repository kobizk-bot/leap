export function main() { try { class A { [A.name]() {} } return "no error"; } catch (e) { return e.name; } }
