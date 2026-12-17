export function main() {
  const a=[1,2];a.constructor=null;return [a.toReversed(),a.toSorted(),a.toSpliced(1,1),a.with(0,7)];
}
