class Box<T> { value: T; constructor(value: T) { this.value = value; } get current(): T { return this.value; } }
export function main() { return new Box<number>(5).current; }
