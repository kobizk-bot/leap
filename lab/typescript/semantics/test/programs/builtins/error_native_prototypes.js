export function main() {
  return [new TypeError() instanceof Error,new TypeError() instanceof TypeError,new RangeError() instanceof TypeError,Object.prototype.toString.call(Error.prototype)];
}
