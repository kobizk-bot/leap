export function main() {
  const o=Object.create(String.prototype);o.toString=()=>"ab";return Array.from(o);
}
