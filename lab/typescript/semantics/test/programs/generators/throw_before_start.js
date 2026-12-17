function* g() { try { yield 1; } catch (e) { return "inner"; } }
export function main() { const it = g(); try { it.throw(4); } catch (e) { return [e, it.next()]; } }
