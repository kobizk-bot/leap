export function main() {
  const r = [];
  for (const name of ["get", "set", "has", "delete", "clear", "entries", "keys", "values"]) {
    try { Map.prototype[name].call(new Set(), 1); r.push("ok"); } catch (e) { r.push(e.name); }
  }
  try { Object.getOwnPropertyDescriptor(Map.prototype, "size").get.call([]); } catch (e) { r.push(e.name); }
  return r;
}
