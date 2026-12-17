export function main() {
  const a = [1, 2, 3, 4]; Object.defineProperty(a, "1", {configurable: false}); try {Object.defineProperty(a, "length", {value: 0, writable: false});} catch(e){return [e instanceof TypeError, a, Object.getOwnPropertyDescriptor(a, "length")];} return false;
}
