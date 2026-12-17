export function main() {
  return [{k:1,id:"a"},{k:0,id:"b"},{k:1,id:"c"},{k:0,id:"d"}].sort((a,b)=>a.k-b.k).map(v=>v.id);
}
