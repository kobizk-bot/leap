class A { get v() { return "inst"; } static get v() { return "static"; } }
export function main() { return [new A().v, A.v]; }
