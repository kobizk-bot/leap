export function main() {
  function f(){try{return arguments.callee;} catch(e){return e instanceof TypeError;}} return f();
}
