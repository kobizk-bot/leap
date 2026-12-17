export function main() { const x = {f() { return (() => this)(); }}; return x.f() === x; }
