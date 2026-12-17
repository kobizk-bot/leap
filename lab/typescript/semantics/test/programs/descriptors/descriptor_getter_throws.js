export function main() {
  const d = {}; Object.defineProperty(d, "enumerable", {get: function(){throw 17;}}); try {Object.defineProperty({}, "x", d);} catch(e){return e;} return false;
}
