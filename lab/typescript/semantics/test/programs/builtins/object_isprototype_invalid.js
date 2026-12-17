export function main() {
  try{Object.prototype.isPrototypeOf.call(null,{});}catch(e){return e.name;}return false;
}
