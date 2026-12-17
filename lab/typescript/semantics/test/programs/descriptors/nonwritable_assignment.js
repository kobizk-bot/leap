export function main() {
  const o = {}; Object.defineProperty(o, "x", {value: 1}); try { o.x = 2; } catch (e) { return [e instanceof TypeError, o.x]; } return false;
}
