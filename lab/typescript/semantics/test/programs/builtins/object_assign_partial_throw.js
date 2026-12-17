export function main() {
  const o={};const p=Object.freeze({});Object.assign(o,{a:1});try{Object.assign(p,{b:2});}catch(e){return [o,e.name,Object.keys(p)];}return false;
}
