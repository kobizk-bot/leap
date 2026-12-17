let seen;
const o = { set v(x) { seen = x; } };
export function main() { o.v = 7; return [o.v, seen]; }
