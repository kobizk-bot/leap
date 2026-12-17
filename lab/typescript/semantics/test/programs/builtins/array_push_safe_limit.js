export function main() {
  const o={length:9007199254740991};try{Array.prototype.push.call(o,1);}catch(e){return [e.name,o.length,Object.keys(o)];}return false;
}
