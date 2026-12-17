export function main() {
  function f(a,b,c){return [this.x,a,b,c];}return f.apply({x:1},{0:2,2:4,length:3});
}
