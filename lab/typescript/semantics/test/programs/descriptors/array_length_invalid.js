export function main() {
  const a = []; try {Object.defineProperty(a, "length", {value: 1.5});} catch(e){return e instanceof RangeError;} return false;
}
