export function main() {
  const o = {}; try {o.__proto__ = o;} catch(e){return e instanceof TypeError;} return false;
}
