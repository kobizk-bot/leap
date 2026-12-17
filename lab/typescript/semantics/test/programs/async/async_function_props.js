async function f(a, b) {}
export function main() { const AF = Object.getPrototypeOf(f); return [f.length, f.name, "prototype" in f, Object.prototype.toString.call(f), AF === Object.getPrototypeOf(async () => {})]; }
