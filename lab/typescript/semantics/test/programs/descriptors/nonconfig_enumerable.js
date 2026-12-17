export function main() {
  const o = {}; Object.defineProperty(o, "x", {}); try { Object.defineProperty(o, "x", {enumerable: true}); } catch (e) { return e instanceof TypeError; } return false;
}
