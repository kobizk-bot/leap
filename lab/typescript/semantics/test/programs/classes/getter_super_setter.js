class Base { get value() { return this.stored; } set value(v) { this.stored = v * 2; } }
class Child extends Base { get value() { return super.value + 1; } set value(v) { super.value = v; } }
export function main() { const c = new Child(); c.value = 5; return [c.value, c.stored]; }
