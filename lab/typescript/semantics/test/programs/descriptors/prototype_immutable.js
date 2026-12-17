export function main() {
  try {Object.setPrototypeOf(Object.prototype, {});} catch(e){return e instanceof TypeError;} return false;
}
