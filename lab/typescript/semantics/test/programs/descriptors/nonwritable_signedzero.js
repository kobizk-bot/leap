export function main() {
  const o = {}; Object.defineProperty(o, "x", {value: 0}); try { Object.defineProperty(o, "x", {value: -0}); } catch (e) { return e instanceof TypeError; } return false;
}
