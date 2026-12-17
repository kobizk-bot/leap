export function main() {
  const o=Object.freeze({a:1});try{Object.assign(o,{a:2});}catch(e){return [e.name,o.a];}return false;
}
