export function main() {
  const s = new Set(["a", "b", "c"]);
  const seen = [];
  let readded = false;
  s.forEach((v, k, set) => { seen.push(v + k + (set === s)); if (v === "a" && !readded) { readded = true; s.delete("a"); s.add("a"); } if (v === "b") s.delete("c"); });
  return seen;
}
