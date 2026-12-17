const o = { async f() { return "ok"; }, async [Symbol.for("k")]() { return 1; } };
export async function main() { return [await o.f(), o.f.name, typeof o.f.prototype]; }
