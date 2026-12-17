export function main() { try { class A { static ["prototype"]() {} } return "no error"; } catch (e) { return e.name; } }
