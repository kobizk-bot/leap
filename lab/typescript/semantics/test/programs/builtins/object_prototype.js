export function main() {
  const p={x:1}; const o=Object.create(p);return [Object.getPrototypeOf(o)===p,p.isPrototypeOf(o),o.x,o.hasOwnProperty("x")];
}
