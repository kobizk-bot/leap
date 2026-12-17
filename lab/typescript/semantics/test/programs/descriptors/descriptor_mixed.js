export function main() {
  try {Object.defineProperty({}, "x", {get: undefined, writable: false});} catch(e){return e instanceof TypeError;} return false;
}
