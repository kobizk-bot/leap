export function main() {
  let log = ""; const x = {valueOf() { log += "x"; return NaN; }}; const y = {valueOf() { log += "y"; return 1; }}; const r = Math.max(x,y); return [r,log];
}
