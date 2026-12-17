export function main() {
  const a = {}; const b = Object.create(a); const c = Object.create(b); try {Object.setPrototypeOf(a, c);} catch(e){return [e instanceof TypeError, Object.getPrototypeOf(a) === Object.prototype];} return false;
}
