export function main() {
  const a=[1,2];return Array.from(a,(v,i)=>{if(i===0)a.push(3);return v;});
}
