export function main() {
  try{Object.getPrototypeOf(null);}catch(e){return e instanceof TypeError;}return false;
}
