const log = [];
export async function main() {
  Promise.resolve().finally(() => log.push("finally")).then(() => log.push("after finally"));
  Promise.resolve().then(() => log.push("t1")).then(() => log.push("t2")).then(() => log.push("t3")).then(() => log.push("t4"));
  await new Promise(r => setTimeout(r, 0));
  return log;
}
