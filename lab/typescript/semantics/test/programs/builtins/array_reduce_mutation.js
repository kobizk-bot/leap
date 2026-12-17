export function main() {
  const a=[1,2,3];return a.reduce((s,v,i)=>{if(i===0)a[1]=8;return s+v;},0);
}
