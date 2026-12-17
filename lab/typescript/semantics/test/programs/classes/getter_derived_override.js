class Base { get value() { return 3; } }
class Child extends Base { get value() { return super.value * 2; } }
export function main() { return [new Base().value, new Child().value]; }
