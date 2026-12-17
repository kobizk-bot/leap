export function main() {
  [,] = {
    [Symbol.iterator]() { return this; },
    next() { return { get value() { throw 0; } }; }
  };
}
