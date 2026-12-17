export function main() {
  const o = Object.preventExtensions({}); try {Object.setPrototypeOf(o, null);} catch(e){return e instanceof TypeError;} return false;
}
