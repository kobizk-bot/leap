let it;
function* g() { try { it.next(); } catch (e) { yield e.constructor.name; } }
export function main() { it = g(); return it.next(); }
