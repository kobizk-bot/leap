export function main() {
  function f(){return this;}return [f.call(null)===null,f.call(3)===3,f.call(undefined)===undefined];
}
