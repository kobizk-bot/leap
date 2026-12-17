export function main() {
  const o={a:1}; return [Object.freeze(o)===o,Object.isFrozen(o),Object.keys(o)];
}
