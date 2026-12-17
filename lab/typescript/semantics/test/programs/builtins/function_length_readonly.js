export function main() {
  try{Array.prototype.map.length=3;}catch(e){return [e.name,Array.prototype.map.length];}return false;
}
