export function main() {
  const o = {}; Object.defineProperty(o, "x", {}); try { Object.defineProperty(o, "x", {configurable: true}); } catch (e) { return e instanceof TypeError; } return false;
}
