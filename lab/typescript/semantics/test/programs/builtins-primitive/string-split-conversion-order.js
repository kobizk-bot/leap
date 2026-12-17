export function main() {
  let log=""; const s={toString(){log+="s";return "a,b";}}; const separator={toString(){log+="r";return ",";}}; const limit={valueOf(){log+="l";return 0;}}; const result=String.prototype.split.call(s,separator,limit);return [result,log];
}
