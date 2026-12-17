class Base<T> { value: T; constructor(value: T) { this.value = value; } read(): T { return this.value; } }
class Derived extends Base<string> { override read(): string { return super.read().toUpperCase(); } }
export function main() { return new Derived('hello').read(); }
