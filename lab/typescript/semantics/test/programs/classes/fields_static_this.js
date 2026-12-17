class A { static a = 1; static b = this.a + 1; static c = () => this.b; }
export function main() { return [A.b, A.c()]; }
