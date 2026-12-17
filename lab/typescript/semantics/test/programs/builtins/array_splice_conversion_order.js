export function main() {
  const a=[1,2,3];const count={valueOf(){a[1]=8;return 1;}};return [a.splice(1,count),a];
}
