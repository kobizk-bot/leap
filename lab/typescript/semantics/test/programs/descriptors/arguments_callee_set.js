export function main() {
  function f(){try{arguments.callee = 1;} catch(e){return e instanceof TypeError;} return false;} return f();
}
