export function main() {
  const o = {}; return [Object.isExtensible(o), Object.preventExtensions(o) === o, Object.isExtensible(o), Object.isExtensible(1)];
}
