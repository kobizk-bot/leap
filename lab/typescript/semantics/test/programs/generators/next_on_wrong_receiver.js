function* g() {}
export function main() { const next = g().next; try { next.call({}); return "no"; } catch (e) { return [e.constructor.name, next.length, next.name]; } }
