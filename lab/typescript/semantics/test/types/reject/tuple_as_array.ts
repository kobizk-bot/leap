// expect: 4:9: 'xs': type '[number, string]' is not assignable to type '(string | number)[]': a mutable tuple is not a mutable array
export function main(): number {
  const pair: [number, string] = [1, "a"];
  const xs: (number | string)[] = pair;
  xs.push(2);
  return pair.length;
}
