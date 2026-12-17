export function main() {
  return [Error("x").toString(),new TypeError("x").toString(),RangeError("x").toString(),new ReferenceError("x").toString(),SyntaxError("x").toString()];
}
