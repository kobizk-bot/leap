export function main() {
  const p={inherited:1}; const o=Object.create(p); o.x=2; return Object.assign({},null,undefined,o,{x:3,y:4});
}
