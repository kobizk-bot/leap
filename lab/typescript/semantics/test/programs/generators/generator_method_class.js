class Bag { constructor() { this.xs = [3, 1]; } *[Symbol.iterator]() { yield* this.xs; } static *count() { yield 0; } }
export function main() { return [[...new Bag()], [...Bag.count()]]; }
