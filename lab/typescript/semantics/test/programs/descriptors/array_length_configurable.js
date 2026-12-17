export function main() {
  try {Object.defineProperty([], "length", {configurable: true});} catch(e){return e instanceof TypeError;} return false;
}
