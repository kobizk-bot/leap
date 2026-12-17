export function main() {
  let log="";const k={toString(){log+="k";return "x";}};try{Object.prototype.hasOwnProperty.call(null,k);}catch(e){return [log,e.name];}return false;
}
