function* g() { yield "a"; yield "b"; yield "c"; }
export function main() { return [...g(), ...g()]; }
