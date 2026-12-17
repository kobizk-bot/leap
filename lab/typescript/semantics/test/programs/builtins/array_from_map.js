export function main() {
  return Array.from({0:2,1:3,length:2},function(v,i){return v*this.x+i;},{x:4});
}
