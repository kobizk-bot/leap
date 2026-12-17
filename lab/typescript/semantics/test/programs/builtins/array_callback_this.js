export function main() {
  return [2,3].map(function(v){return v*this.factor;},{factor:4});
}
