class MyError extends Error { constructor(m) { super(m); this.extra = 1; } }
export function main() { const e = new MyError("x"); return [e instanceof MyError, e instanceof Error, e.message, e.extra, Object.getPrototypeOf(e) === MyError.prototype]; }
