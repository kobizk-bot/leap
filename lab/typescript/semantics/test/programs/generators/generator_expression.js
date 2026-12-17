const g = function* named() { yield typeof named; };
export function main() { return [g.name, [...g()]]; }
