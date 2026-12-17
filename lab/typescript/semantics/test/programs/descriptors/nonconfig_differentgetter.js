export function main() {
  const o = {}; Object.defineProperty(o, "x", {get: function(){return 1;}}); try {Object.defineProperty(o, "x", {get: function(){return 1;}});} catch(e){return e instanceof TypeError;} return false;
}
