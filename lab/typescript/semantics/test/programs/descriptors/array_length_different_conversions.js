export function main() {
  const a = [1]; let n = 0; const v = {valueOf: function(){return ++n;}}; try {a.length = v;} catch(e){return [e instanceof RangeError, n, a];} return false;
}
