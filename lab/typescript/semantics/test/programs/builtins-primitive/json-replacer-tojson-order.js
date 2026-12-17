export function main() {
  let log = ""; const x = {toJSON(k) { log += "t" + k; return {a:1}; }}; const text = JSON.stringify(x, function(k,v) { log += "r"+k; return v; }); return [text,log];
}
