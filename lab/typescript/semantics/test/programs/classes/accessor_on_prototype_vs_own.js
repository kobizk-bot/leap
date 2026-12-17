class A { get v() { return "proto:" + this.tag; } set v(x) { this.tag = x; } }
export function main() { const a = new A(); a.v = "t"; const own = { ...a }; return [a.v, own.tag, own.v]; }
