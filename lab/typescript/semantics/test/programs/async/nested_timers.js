const log = [];
export async function main() {
  setTimeout(() => { log.push("a"); setTimeout(() => log.push("c"), 4); }, 1);
  setTimeout(() => log.push("b"), 2);
  setTimeout(() => log.push("d"), 3);
  await new Promise(r => setTimeout(r, 10));
  return log;
}
