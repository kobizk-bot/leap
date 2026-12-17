export function main() {
  const o = {v: 0}; Object.defineProperty(o, "x", {set: function(v){this.v = v;}}); o.x = 8; return [o.v, o.x];
}
