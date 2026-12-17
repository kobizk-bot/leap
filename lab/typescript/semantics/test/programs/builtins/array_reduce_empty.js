export function main() {
  try{[,].reduce((a,v)=>a+v);}catch(e){return e instanceof TypeError;}return false;
}
