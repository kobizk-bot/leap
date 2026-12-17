export function main() {
  const a=[1,2,3];let s="";a.forEach((v,i)=>{s+=v;if(i===0)a.length=1;});return s;
}
