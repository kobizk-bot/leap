export function main() { let first; const out = {}; [first, ...[out.second, ...out.tail]] = [1, 2, 3, 4]; return [first, out]; }
