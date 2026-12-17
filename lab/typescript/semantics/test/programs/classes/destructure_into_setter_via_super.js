class A {}
class B extends A { run() { [super.x, this.y] = [1, 2]; return [this.x, this.y]; } }
export function main() { return new B().run(); }
