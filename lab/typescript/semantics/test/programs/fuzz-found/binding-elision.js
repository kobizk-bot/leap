export function main() {
  const [,] = {
    [Symbol.iterator]() { return this; },
    next() { return { get value() { throw 0; } }; }
  };
}
