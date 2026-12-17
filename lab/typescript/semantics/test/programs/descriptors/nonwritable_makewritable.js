export function main() {
  const o = {}; Object.defineProperty(o, "x", {value: 1}); try { Object.defineProperty(o, "x", {writable: true}); } catch (e) { return e instanceof TypeError; } return false;
}
