export function main() {
  return JSON.stringify({a:1,b:2}, function(k,v) { if (k === "a") return undefined; return v; });
}
