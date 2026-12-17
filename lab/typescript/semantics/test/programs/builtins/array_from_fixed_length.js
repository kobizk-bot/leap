export function main() {
  const a={0:1,1:2,length:2};return Array.from(a,(v,i)=>{a.length=1;return v;});
}
