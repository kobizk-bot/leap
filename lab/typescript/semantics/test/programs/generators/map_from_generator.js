function* pairs() { yield ["a", 1]; yield ["b", 2]; }
export function main() { const m = new Map(pairs()); return [m.get("b"), [...new Set(pairs())].length, Array.from(pairs(), p => p[0])]; }
