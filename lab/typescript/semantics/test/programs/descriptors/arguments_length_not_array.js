export function main() {
  function f(){arguments[4] = 7; const before = arguments.length; arguments.length = 0; return [before, arguments[0], arguments[4], Object.getOwnPropertyNames(arguments)];} return f(1);
}
