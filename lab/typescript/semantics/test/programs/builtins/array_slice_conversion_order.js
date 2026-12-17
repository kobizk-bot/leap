export function main() {
  const a=[1,2,3];const start={valueOf(){a[1]=8;return 1;}};return a.slice(start);
}
