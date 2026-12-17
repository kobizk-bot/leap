export function main() {
  const x={a:1,b:2}; return JSON.stringify(x,function(k,v){if(k === "a") this.b=3; return v;});
}
