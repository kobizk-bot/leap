export function main() { let calls = 0; const service = {}; const result = service.run?.(++calls); return [result, calls]; }
