export function main() {
  const a=[1,2,3];return a.map((v,i)=>{if(i===0){a[1]=7;a.push(4);}return v;});
}
