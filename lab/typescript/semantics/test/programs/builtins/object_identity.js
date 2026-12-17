export function main() {
  const o={a:1}; return Object(o) === o && new Object(o) === o;
}
