export function main() {
  const o = {}; Object.defineProperty(o, "x", {get: function(){return 2;}}); try {o.x = 1;} catch(e) {return e instanceof TypeError;} return false;
}
