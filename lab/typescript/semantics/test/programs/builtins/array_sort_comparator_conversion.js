export function main() {
  return [3,1,2].sort((a,b)=>({valueOf(){return a-b;}}));
}
