export function main() {
  const a=[,3,undefined,1,,];a.sort();return [a,Object.keys(a),3 in a,4 in a];
}
