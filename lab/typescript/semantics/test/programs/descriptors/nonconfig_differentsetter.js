export function main() {
  const o = {}; Object.defineProperty(o, "x", {set: function(v){}}); try {Object.defineProperty(o, "x", {set: undefined});} catch(e){return e instanceof TypeError;} return false;
}
