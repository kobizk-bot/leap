// expect: 4:9: 'wide': type '{ value: "a" }' is not assignable to type '{ value: string }': property 'value' is mutable, so its type '"a"' must be the same as 'string'
export function main(): string {
  const box: { value: "a" } = { value: "a" };
  const wide: { value: string } = box;
  wide.value = "b";
  return box.value;
}
