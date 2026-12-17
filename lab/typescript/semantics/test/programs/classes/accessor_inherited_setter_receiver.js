class P { set x(v) { this.y = v * 2; } }
export function main() { const o = new P(); o.x = 4; return [o.y, { ...o }, "x" in o]; }
