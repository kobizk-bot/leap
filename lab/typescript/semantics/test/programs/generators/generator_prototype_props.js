function* g() {}
export function main() { const d = Object.getOwnPropertyDescriptor(g, "prototype"); return [d.writable, d.enumerable, d.configurable, Object.getOwnPropertyNames(g.prototype).length]; }
