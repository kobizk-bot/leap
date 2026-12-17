export function main() {
  const o = {}; Object.defineProperty(o, "y", {value: 0}); try {Object.defineProperties(o, {x: {value: 1}, y: {value: 2}, z: {value: 3}});} catch(e){return [e instanceof TypeError, Object.getOwnPropertyNames(o), o.x, o.y];} return false;
}
