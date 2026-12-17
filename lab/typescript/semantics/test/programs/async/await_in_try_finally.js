const log = [];
export async function main() { try { await null; log.push("try"); throw "e"; } catch (e) { await null; log.push("catch " + e); } finally { await null; log.push("finally"); } return log; }
