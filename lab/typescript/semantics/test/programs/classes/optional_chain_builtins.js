export function main() { const arr = [1, 2]; const none = null; return [arr?.map(x => x * 2), none?.map(x => x), arr.missing?.(1), "abc"?.toUpperCase?.()]; }
