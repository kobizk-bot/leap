const log = [];
async function f() { return Promise.resolve(1); }
export async function main() {
  f().then(() => log.push("f"));
  Promise.resolve().then(() => log.push("1")).then(() => log.push("2")).then(() => log.push("3")).then(() => log.push("4"));
  await new Promise(r => setTimeout(r, 0));
  return log;
}
