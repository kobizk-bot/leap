export function main() {
  try{Error.prototype.toString.call(3);}catch(e){return e.name;}return false;
}
