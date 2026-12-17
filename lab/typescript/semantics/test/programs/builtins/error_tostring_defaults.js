export function main() {
  return [Error.prototype.toString.call({}),Error.prototype.toString.call({name:"",message:"m"}),Error.prototype.toString.call({name:"N",message:""})];
}
