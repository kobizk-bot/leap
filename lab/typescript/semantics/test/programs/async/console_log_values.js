export function main() {
  console.log("plain", 1, -0, 1.5, true, null, undefined, Symbol("s"));
  console.log([1, "a", [2, [3]]], { a: 1, "b-c": "it's", d: { e: [] } });
  console.log({ x: { y: { z: { w: 1 } } } }, [[[[1]]]]);
  console.log({ aaaaaaaaaaaaaaaaaaaa: 1, bbbbbbbbbbbbbbbbbbbbbbbbbb: 2, cccccccccccccccccccccccc: 3, ddd: 4 });
  console.log({ get g() { return 1; }, set s(v) {}, get gs() { return 1; }, set gs(v) {} }, {}, []);
  console.log();
  return 0;
}
