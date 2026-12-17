export function main() {
  return [1,2].flatMap(v=>({0:v,length:1}));
}
