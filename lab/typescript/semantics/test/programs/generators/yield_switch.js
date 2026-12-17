function* g(x) { switch (x) { case 1: yield "one"; case 2: yield "two"; break; default: yield "other"; } }
export function main() { return [[...g(1)], [...g(2)], [...g(3)]]; }
