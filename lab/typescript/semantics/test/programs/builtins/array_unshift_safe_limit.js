export function main() {
  try{Array.prototype.unshift.call({length:9007199254740991},1);}catch(e){return e.name;}return false;
}
