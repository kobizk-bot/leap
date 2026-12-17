export function main() {
  const o=Object.create({1:7});o[0]=3;o.length=3;return Array.prototype.reduce.call(o,(s,v)=>s+v);
}
