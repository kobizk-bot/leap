const log = [];
export async function main() {
  const p = new Promise(r => r(Promise.resolve(1)));
  p.then(() => log.push("p"));
  Promise.resolve().then(() => log.push("a")).then(() => log.push("b")).then(() => log.push("c"));
  await new Promise(r => setTimeout(r, 0));
  return log;
}
