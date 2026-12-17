export function main() {
  const a = Object.setPrototypeOf([["a", 1]], null);
  try {return Object.fromEntries(a);} catch (e) {return e instanceof TypeError;}
}
