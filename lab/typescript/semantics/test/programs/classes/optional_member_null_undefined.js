export function main() { const a = null; const b = undefined; const c = { x: 1 }; return [a?.x, b?.x, c?.x, a?.[0], c?.["x"]]; }
