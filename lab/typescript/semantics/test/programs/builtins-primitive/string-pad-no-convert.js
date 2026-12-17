export function main() {
  return "abc".padEnd(2, {toString() { throw 7; }});
}
