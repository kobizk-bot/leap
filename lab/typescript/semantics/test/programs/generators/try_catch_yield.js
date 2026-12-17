function* g() { try { yield 1; throw new Error("e"); } catch (e) { yield "c"; } finally { yield "f"; } }
export function main() { return [...g()]; }
