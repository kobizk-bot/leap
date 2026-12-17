export function main() {
  const r = [];
  for (const v of [{}, 1, undefined, null, true]) {
    try { for (const x of v) {} r.push("ok"); } catch (e) { r.push(e instanceof TypeError); }
  }
  return r;
}
