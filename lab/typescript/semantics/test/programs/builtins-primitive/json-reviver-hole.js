export function main() {
  const a = JSON.parse("[1,2]", function(k,v) { if (k === "0") return undefined; return v; }); return [a.length, 0 in a, a[1]];
}
