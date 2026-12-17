export function main() {
  function f(){return this;}return f.apply(3,null);
}
