export function main() { let calls = 0; const x = null; const result = x?.run(++calls); return [result, calls]; }
