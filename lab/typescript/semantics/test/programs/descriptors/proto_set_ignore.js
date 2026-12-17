export function main() {
  const o = {}; o.__proto__ = 7; return Object.getPrototypeOf(o) === Object.prototype;
}
