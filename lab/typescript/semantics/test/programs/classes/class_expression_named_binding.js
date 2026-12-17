const F = class Inner { who() { return Inner === F; } };
export function main() { return [new F().who(), F.name]; }
