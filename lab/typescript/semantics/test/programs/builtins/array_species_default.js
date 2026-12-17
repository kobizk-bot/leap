export function main() {
  const a=[1,2];a.constructor=undefined;return a.map(v=>v+1);
}
