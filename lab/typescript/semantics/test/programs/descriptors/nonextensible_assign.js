export function main() {
  const o = Object.preventExtensions({}); try {o.x = 1;} catch(e){return e instanceof TypeError;} return false;
}
