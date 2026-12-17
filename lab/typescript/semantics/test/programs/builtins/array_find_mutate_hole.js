export function main() {
  const a=[1,,3];return a.findIndex((v,i)=>{if(i===0)a[1]=7;return v===7;});
}
