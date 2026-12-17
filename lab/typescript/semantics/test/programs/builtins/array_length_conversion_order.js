export function main() {
  const o={0:1,length:{valueOf(){o[1]=2;return 2;}}};return Array.prototype.map.call(o,v=>v*2);
}
