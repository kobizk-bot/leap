export function main() {
  const x={toJSON(){return 7;}};return JSON.stringify(x,function(k,v){return typeof v === "number" ? v+1 : v;});
}
