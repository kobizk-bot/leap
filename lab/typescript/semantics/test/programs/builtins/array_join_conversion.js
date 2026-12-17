export function main() {
  const a=[1,2];const sep={toString(){a[1]=3;return "-";}};return a.join(sep);
}
