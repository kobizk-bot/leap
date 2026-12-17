export function main() {
  try{[1,2].map(v=>{throw new RangeError("x");});}catch(e){return [e.name,e.message];}return false;
}
