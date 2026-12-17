export function main() {
  const a = Symbol("desc"), b = Symbol(), c = Symbol(undefined), d = Symbol(12);
  return [typeof a, a.description, b.description, c.description, d.description, Symbol("").description, typeof Symbol.iterator];
}
