export async function main() { try { await Promise.any([]); } catch (e) { return [e instanceof AggregateError, e.errors]; } }
