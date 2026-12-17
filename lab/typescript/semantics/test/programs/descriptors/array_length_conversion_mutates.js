export function main() {
  const a = [1]; const v = {valueOf: function(){Object.defineProperty(a, "length", {writable: false}); return 0;}}; try {Object.defineProperty(a, "length", {value: v});} catch(e){return [e instanceof TypeError, a];} return false;
}
