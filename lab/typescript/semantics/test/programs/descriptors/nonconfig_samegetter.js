export function main() {
  const o = {}; const g = function(){return 1;}; Object.defineProperty(o, "x", {get: g}); Object.defineProperty(o, "x", {get: g}); return o.x;
}
