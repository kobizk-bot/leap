export function main() {
  let n=0;const a=[undefined,2,1];a.sort((a,b)=>{n++;return a-b;});return [a,n>0];
}
