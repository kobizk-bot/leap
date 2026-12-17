export function main() {
  return [{k:1,id:1},{k:0,id:2},{k:1,id:3}].toSorted((a,b)=>a.k-b.k).map(v=>v.id);
}
