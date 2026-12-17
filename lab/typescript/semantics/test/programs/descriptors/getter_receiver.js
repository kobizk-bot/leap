export function main() {
  const o = {v: 9}; Object.defineProperty(o, "x", {get: function(){return this.v;}}); return o.x;
}
