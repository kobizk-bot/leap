export function main() {
  function f(){const out = []; for(const x of arguments){out.push(x); arguments.length = 1;} return out;} return f(1, 2, 3);
}
