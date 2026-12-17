export function main() {
  function f() {
    const args = arguments;
    return Array.from(args, function(value, index) {
      if (index === 0) {args[1] = 9; args.length = 2;}
      return value;
    });
  }
  return f(1);
}
