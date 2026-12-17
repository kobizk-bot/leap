export function main() {
  function f(){const clone = Object.create(null, Object.getOwnPropertyDescriptors(arguments)); return [[...clone], Object.prototype.toString.call(clone)];} return f(1, 2);
}
