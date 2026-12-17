const log = [];
export async function main() { try { await Promise.reject("r").finally(() => log.push("f")); } catch (e) { return [e, log]; } }
