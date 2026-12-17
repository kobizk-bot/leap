export function main() {
  return JSON.parse("{\"a\":1,\"b\":[2,3]}", function(k,v) { if (k === "a") return undefined; if (typeof v === "number") return v * 2; return v; });
}
