export function main() {
  function f(){const d = Object.getOwnPropertyDescriptor(arguments, "callee"); return [d.get === d.set, Object.isExtensible(d.get), Object.getOwnPropertyDescriptors(d.get)];} return f();
}
