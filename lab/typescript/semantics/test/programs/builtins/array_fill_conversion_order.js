export function main() {
  let log="";const start={valueOf(){log+="s";return 0;}};const end={valueOf(){log+="e";return 1;}};return [[1,2].fill(7,start,end),log];
}
