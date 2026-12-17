export function main() {
  let log = ""; JSON.parse("{\"a\":[1,2],\"b\":3}", function(k,v) { log += "["+k+"]"; return v; }); return log;
}
