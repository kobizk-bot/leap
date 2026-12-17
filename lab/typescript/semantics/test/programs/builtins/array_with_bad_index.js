export function main() {
  try{[1,2].with(-3,9);}catch(e){return e instanceof RangeError;}return false;
}
