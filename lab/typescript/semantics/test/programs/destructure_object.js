export function main() { const {a: x = true, ["b"]: y, ...rest} = {b: false, c: null}; return [x, y, rest]; }
