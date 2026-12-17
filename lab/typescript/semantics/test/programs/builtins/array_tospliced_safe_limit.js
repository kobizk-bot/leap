export function main() {
  try{Array.prototype.toSpliced.call({length:9007199254740991},0,0,1);}catch(e){return e.name;}return false;
}
