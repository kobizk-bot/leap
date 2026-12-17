export function main() {
  const o = {}; Object.defineProperty(o, "x", {value: 1}); try {Object.defineProperty(o, "x", {get: function(){return 2;}});} catch(e) {return e instanceof TypeError;} return false;
}
