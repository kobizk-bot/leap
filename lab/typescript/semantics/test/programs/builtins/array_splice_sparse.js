export function main() {
  const a=[,1,,3];const b=a.splice(0,3,5);return [a,b,0 in b,2 in b];
}
