export function main() {
  const s = Object.getOwnPropertyDescriptor(Object.prototype, "__proto__").set; try {s.call(null, {});} catch(e){return e instanceof TypeError;} return false;
}
