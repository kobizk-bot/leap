export function main() {
  const p = {}; const o = Object.preventExtensions(Object.create(p)); return Object.setPrototypeOf(o, p) === o;
}
