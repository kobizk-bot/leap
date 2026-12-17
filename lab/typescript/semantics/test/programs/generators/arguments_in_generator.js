function* g() { yield arguments.length; yield arguments[1]; }
export function main() { return [...g(1, "b", 3)]; }
