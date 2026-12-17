export function main() {
  const a=[1,2,3];return a.findLastIndex((v,i)=>{if(i===2)a[0]=7;return v===7;});
}
