export function main() {
  try { Object.fromEntries([1]); } catch(e) {return e instanceof TypeError;} return false;
}
