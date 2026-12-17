export function main() {
  function f(){const {length, ...ds} = Object.getOwnPropertyDescriptors(arguments); Object.defineProperties(String.prototype, ds); return [..."😀"];} return f();
}
