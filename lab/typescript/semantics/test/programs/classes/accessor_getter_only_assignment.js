const o = { get v() { return 1; } };
export function main() { try { o.v = 2; return "no error"; } catch (e) { return [e.name, o.v]; } }
