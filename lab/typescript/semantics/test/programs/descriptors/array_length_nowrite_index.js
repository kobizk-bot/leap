export function main() {
  const a = [1, 2]; Object.defineProperty(a, "length", {writable: false}); a[0] = 9; try {Object.defineProperty(a, "2", {value: 3});} catch(e){return [e instanceof TypeError, a];} return false;
}
