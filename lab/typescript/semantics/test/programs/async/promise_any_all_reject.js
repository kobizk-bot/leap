export async function main() { try { await Promise.any([Promise.reject(1), Promise.reject(2)]); } catch (e) { return [e.constructor.name, e.errors]; } }
