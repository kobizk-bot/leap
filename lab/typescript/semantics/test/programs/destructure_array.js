export function main() { const [x, , y = true, ...rest] = [false, null, undefined, null]; return [x, y, rest]; }
