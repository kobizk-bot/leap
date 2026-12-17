export function main() {
  const a = [1]; Object.defineProperty(a, "length", {writable: false}); try {a.push(2);} catch(e){return [e instanceof TypeError, a, Object.getOwnPropertyDescriptor(a, "length")];} return false;
}
