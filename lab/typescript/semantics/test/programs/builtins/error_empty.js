export function main() {
  const e=Error();return [e.toString(),e.hasOwnProperty("message"),e.hasOwnProperty("cause")];
}
