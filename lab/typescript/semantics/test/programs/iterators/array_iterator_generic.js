export function main() {
  const arrayLike = { length: 3, 0: "a", 2: "c" };
  return [[...Array.prototype.values.call(arrayLike)], [...Array.prototype.entries.call("hi")], Array.from(Array.prototype.keys.call({ length: 2 }))];
}
