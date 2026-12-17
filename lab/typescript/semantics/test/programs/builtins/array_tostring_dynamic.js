export function main() {
  const a=[];a.join=function(){return this.length+"!";};return a.toString();
}
