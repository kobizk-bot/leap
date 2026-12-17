class A { get who() { return this.tag; } }
class B extends A { constructor() { super(); this.tag = "B"; } get who() { return "via " + super.who; } }
export function main() { return new B().who; }
