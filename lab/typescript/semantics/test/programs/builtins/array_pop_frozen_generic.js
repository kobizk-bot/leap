export function main() {
  const o=Object.freeze({0:1,length:1});try{Array.prototype.pop.call(o);}catch(e){return [e.name,o.length,o[0]];}return false;
}
