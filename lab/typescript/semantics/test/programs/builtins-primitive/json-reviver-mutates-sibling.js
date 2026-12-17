export function main() {
  return JSON.parse("{\"a\":1,\"b\":2}",function(k,v){if(k === "a") this.b=9; return v;});
}
