// expect: 4:3: unreachable code must lie in the typed language
export function f(): number {
  return 1;
  {
    var q: number = 0;
  }
}
