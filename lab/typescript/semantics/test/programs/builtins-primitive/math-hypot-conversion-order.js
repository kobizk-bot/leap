export function main() {
  let log="";const a={valueOf(){log+="a";return Infinity;}};const b={valueOf(){log+="b";return NaN;}};return [Math.hypot(a,b),log];
}
