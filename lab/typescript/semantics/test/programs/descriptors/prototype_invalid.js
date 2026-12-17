export function main() {
  try {Object.setPrototypeOf(3, 2);} catch(e){return e instanceof TypeError;} return false;
}
