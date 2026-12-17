export function main() {
  let log="";const digits={valueOf(){log+="f";return 101;}};try {Number.prototype.toFixed.call("x",digits);}catch(e){return [e.name,log];}
}
