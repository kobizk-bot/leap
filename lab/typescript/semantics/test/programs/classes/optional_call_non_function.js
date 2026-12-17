export function main() { const o = { f: 1 }; try { o.f?.(); return "no error"; } catch (e) { return e.name; } }
