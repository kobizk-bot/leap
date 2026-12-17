export function main() {
  const options=Object.create({cause:3});return new TypeError(undefined,options).cause;
}
