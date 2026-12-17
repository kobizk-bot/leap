class A { who() { return this.name; } }
class B extends A { constructor() { super(); this.name = "b"; } who() { return "B:" + super.who(); } }
export function main() { return new B().who(); }
