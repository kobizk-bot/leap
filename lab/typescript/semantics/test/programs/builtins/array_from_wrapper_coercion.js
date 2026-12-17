export function main() {
  const s=Object("abc");s.toString=()=>"xy";return Array.from(s);
}
