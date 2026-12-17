export function main() {
  const a = Object.freeze([1]); try {a[0] = 2;} catch(e){return [e instanceof TypeError, a];} return false;
}
