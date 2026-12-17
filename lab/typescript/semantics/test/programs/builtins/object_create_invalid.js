export function main() {
  try{Object.create(1);}catch(e){return e instanceof TypeError;}return false;
}
