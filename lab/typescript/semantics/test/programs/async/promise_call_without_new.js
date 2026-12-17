export function main() { try { Promise(() => {}); return "no"; } catch (e) { return e.constructor.name; } }
