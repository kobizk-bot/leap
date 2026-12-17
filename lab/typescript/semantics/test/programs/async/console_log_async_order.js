export async function main() {
  console.log("1 sync");
  setTimeout(() => console.log("4 timer"), 0);
  Promise.resolve().then(() => console.log("3 micro"));
  console.log("2 sync");
  await new Promise(r => setTimeout(r, 1));
  console.log("5 after");
  return "end";
}
