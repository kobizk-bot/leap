export function main() {
  const o = {}; try {Object.setPrototypeOf(o, o);} catch(e){return [e instanceof TypeError, Object.getPrototypeOf(o) === Object.prototype];} return false;
}
