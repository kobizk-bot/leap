export function main() {
  const o = Object.preventExtensions({x: 1}); Object.defineProperty(o, "x", {value: 2}); try {Object.defineProperty(o, "y", {value: 3});} catch(e){return [e instanceof TypeError, o.x];} return false;
}
