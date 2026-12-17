async function f() {}
export function main() { try { new f(); return "no"; } catch (e) { return e.constructor.name; } }
