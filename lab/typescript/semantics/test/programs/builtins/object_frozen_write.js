export function main() {
  const o=Object.freeze({a:1}); try{o.a=2;}catch(e){return [e instanceof TypeError,o.a];} return false;
}
