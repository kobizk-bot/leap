async function f(x = (() => { throw new TypeError("param"); })()) { return x; }
export async function main() { const p = f(); try { await p; } catch (e) { return [p instanceof Promise, e.constructor.name]; } }
