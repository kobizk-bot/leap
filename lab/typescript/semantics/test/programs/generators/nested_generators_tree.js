function* walk(t) { if (Array.isArray(t)) { for (const c of t) yield* walk(c); } else yield t; }
export function main() { return [...walk([1, [2, [3, 4]], [[5]]])]; }
