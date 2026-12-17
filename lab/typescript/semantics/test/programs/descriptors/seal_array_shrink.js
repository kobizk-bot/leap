export function main() {
  const a = Object.seal([1, 2]); try {a.length = 0;} catch(e){return [e instanceof TypeError, a.length, a];} return false;
}
