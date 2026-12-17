class A { v = 3; f = () => this.v; g = this.v * 2; }
export function main() { const a = new A(); const f = a.f; a.v = 10; return [f(), a.g]; }
