export function main() {
  function f(){const out = []; for(const x of arguments){out.push(x);} return out;} return f(1, 2, 3);
}
