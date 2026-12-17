export function main() {
  return JSON.stringify({"0":"zero",a:1},[0,"0",new String("a"),true,null]);
}
