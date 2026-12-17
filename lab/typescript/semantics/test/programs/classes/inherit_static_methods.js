class A { static f() { return "A.f:" + this.name; } }
class B extends A { static g() { return super.f() + "/B.g"; } }
export function main() { return [B.f(), B.g()]; }
