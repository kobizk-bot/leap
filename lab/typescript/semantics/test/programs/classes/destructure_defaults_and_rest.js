export function main() { let a, b, rest, o; [a = 10, b = 20, ...rest] = [undefined, 2, 3, 4]; let x, r; ({ x = 5, ...r } = { y: 1, z: 2 }); return [a, b, rest, x, r]; }
