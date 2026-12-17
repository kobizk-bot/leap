export function main() { const f = () => 1; try { class A extends f {} return "no error"; } catch (e) { return e.name; } }
