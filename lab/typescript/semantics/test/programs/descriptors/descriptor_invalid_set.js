export function main() {
  try {Object.defineProperty({}, "x", {set: null});} catch(e){return e instanceof TypeError;} return false;
}
