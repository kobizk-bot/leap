export function main() {
  const o = {}; try {Object.defineProperties(o, {x: {value: 1}, y: {get: 3}});} catch(e) {return [e instanceof TypeError, Object.getOwnPropertyNames(o)];} return false;
}
