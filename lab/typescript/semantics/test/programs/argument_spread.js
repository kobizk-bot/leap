export function main() { function f(a, b) { return a && !b; } return f(...[true, false]); }
