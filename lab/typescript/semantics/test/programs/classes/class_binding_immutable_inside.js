class A { static reassign() { A = 1; } }
export function main() { try { A.reassign(); return "no error"; } catch (e) { return [e.name, typeof A]; } }
