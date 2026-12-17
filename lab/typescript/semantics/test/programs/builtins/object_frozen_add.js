export function main() {
  const o=Object.freeze({}); try{o.x=1;}catch(e){return [e.name,Object.isFrozen(o)];}return false;
}
