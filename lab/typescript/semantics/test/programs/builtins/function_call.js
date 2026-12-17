export function main() {
  function f(a,b){return this.x+a+b;}return f.call({x:3},4,5);
}
