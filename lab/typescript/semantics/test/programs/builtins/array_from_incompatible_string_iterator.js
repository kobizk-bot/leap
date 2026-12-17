export function main() {
  try{Array.from(Object.create(String.prototype));}catch(e){return e.name;}return false;
}
