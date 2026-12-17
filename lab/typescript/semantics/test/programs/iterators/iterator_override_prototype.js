export function main() {
  const original = Array.prototype[Symbol.iterator];
  Array.prototype[Symbol.iterator] = function () { return original.call(["patched"]); };
  const r = [[...[1, 2]], new Set([1, 2]).size];
  Array.prototype[Symbol.iterator] = original;
  r.push([...[1, 2]]);
  return r;
}
