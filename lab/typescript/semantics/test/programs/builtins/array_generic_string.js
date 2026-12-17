export function main() {
  return [Array.prototype.map.call("ab",v=>v+v),Array.prototype.at.call("ab",-1),Array.prototype.join.call("ab","-")];
}
