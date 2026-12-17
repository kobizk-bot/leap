export function main() {
  const key = {toString: function(){return "x";}}; return Object.hasOwn({x: 1}, key);
}
