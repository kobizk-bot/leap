export function main() { let left = 1, right = 2; ({left: right, right: left} = {left, right}); return [left, right]; }
