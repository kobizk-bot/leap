export function main() { function f(a = true, ...rest) { return [a, ...rest]; } return f(undefined, false, null); }
