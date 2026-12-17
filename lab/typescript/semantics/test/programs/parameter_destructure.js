export function main() { function f({a = true}, [x], ...rest) { return [a, x, rest]; } return f({}, [false], null); }
