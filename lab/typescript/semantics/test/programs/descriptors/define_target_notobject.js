export function main() {
  try {Object.defineProperty(null, "x", {});} catch(e){return e instanceof TypeError;} return false;
}
