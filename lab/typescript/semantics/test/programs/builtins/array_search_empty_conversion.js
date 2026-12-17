export function main() {
  let n=0;const f={valueOf(){n++;return 1;}};[].indexOf(1,f);[].lastIndexOf(1,f);[].includes(1,f);return n;
}
