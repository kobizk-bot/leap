function* g() {}
export function main() { try { new g(); return "no"; } catch (e) { return e.constructor.name; } }
