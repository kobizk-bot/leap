export function main() {
  return JSON.parse("1",function(k,v){return this[k] === v;});
}
