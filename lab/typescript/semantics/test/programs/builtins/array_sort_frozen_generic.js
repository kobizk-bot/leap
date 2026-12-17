export function main() {
  const o=Object.freeze({0:2,1:1,length:2});try{Array.prototype.sort.call(o);}catch(e){return [e.name,o[0],o[1]];}return false;
}
