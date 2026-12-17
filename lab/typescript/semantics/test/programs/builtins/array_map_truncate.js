export function main() {
  const a=[1,2,3];const b=a.map((v,i)=>{if(i===0)a.length=1;return v;});return [b,1 in b,b.length];
}
