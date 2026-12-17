export function main() {
  return Array.from([1],function(v){return [this===undefined,v];});
}
