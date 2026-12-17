export function main() {
  const options={cause:1};const message={toString(){options.cause=2;return "m";}};return new Error(message,options).cause;
}
