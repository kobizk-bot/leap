class Mapper { map<T, U>(value: T, f: (value: T) => U): U { return f(value); } }
export function main() { return new Mapper().map<number, string>(3, n => String(n)); }
