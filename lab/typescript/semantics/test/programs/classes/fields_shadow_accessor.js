class A { get x() { return "getter"; } }
class B extends A { x = "field"; }
export function main() { return [new B().x, new A().x]; }
