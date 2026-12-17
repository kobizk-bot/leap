export function main() {
  const a = Object.setPrototypeOf([1], null);
  try {return [...a];} catch (e) {return e instanceof TypeError;}
}
