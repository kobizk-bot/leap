export function main() {
  const x=[1,2]; return JSON.stringify(x,function(k,v){if(k === "0") x[2]=3; return v;});
}
