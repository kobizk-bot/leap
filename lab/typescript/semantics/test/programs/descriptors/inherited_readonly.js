export function main() {
  const p = {}; Object.defineProperty(p, "x", {value: 1}); const o = Object.create(p); try {o.x = 2;} catch(e){return [e instanceof TypeError, Object.hasOwn(o, "x")];} return false;
}
