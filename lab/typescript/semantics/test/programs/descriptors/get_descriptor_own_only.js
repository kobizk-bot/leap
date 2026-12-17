export function main() {
  return Object.getOwnPropertyDescriptor(Object.create({x: 1}), "x");
}
