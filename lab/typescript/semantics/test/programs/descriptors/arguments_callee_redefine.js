export function main() {
  function f(){try{Object.defineProperty(arguments, "callee", {configurable: true});} catch(e){return e instanceof TypeError;} return false;} return f();
}
