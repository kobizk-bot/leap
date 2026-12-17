export function main() {
  let log = ""; const s = {toString() { log += "s"; return "abc"; }}; const needle = {toString() { log += "n"; return "b"; }}; const pos = {valueOf() { log += "p"; return 0; }}; const r = String.prototype.indexOf.call(s, needle, pos); return [r, log];
}
