const v = await Promise.resolve(21);
const log = [];
log.push("module");
export function main() { return [v * 2, log]; }
