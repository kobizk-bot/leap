export function main() {
  try {Object.defineProperty({}, "x", 3);} catch(e){return e instanceof TypeError;} return false;
}
