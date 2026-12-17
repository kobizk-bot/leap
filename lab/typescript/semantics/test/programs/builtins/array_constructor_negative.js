export function main() {
  try{new Array(-1);}catch(e){return e instanceof RangeError;}return false;
}
