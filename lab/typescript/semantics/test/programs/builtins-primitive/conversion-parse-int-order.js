export function main() {
  let log = ""; const s = {toString() { log += "s"; return "10"; }}; const r = {valueOf() { log += "r"; return 2; }}; return [parseInt(s,r), log];
}
