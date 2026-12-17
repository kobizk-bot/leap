export function main() {
  const o=Object.create(null);o.a=2;return [Object.getPrototypeOf(o)===null,Object.keys(o)];
}
