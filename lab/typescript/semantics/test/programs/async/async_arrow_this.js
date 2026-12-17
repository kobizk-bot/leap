class C { constructor() { this.v = 7; } run() { return (async () => { await null; return this.v; })(); } }
export async function main() { return await new C().run(); }
