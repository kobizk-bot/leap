export function main() {
  const o=Object.create(Array.prototype);o[0]=1;o.length=1;return Array.from(o,(v,i)=>{if(i===0){o[1]=2;o.length=2;}return v;});
}
