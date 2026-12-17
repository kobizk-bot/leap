class Svc { async get(x) { await null; return x * 2; } static async make() { return new Svc(); } }
export async function main() { const s = await Svc.make(); return await s.get(21); }
