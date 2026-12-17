export function main() {
  const a = [1, 2, 3]; Object.defineProperty(a, "1", {configurable: false}); try {a.length = 0;} catch(e){return [e instanceof TypeError, a, Object.getOwnPropertyDescriptor(a, "length")];} return false;
}
