export function main() {
  return [1,,2,3].reduceRight((a,v)=>a-v);
}
