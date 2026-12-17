export function main() {
  const o={message:"before"};o.name={toString(){o.message="after";return "N";}};return Error.prototype.toString.call(o);
}
