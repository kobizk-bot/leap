export function main() {
  let log="";const o={name:{toString(){log+="n";return "N";}},message:{toString(){log+="m";return "M";}}};return [Error.prototype.toString.call(o),log];
}
