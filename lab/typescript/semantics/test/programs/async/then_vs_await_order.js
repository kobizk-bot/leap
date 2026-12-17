const log = [];
export async function main() {
  Promise.resolve().then(() => log.push("then1")).then(() => log.push("then2")).then(() => log.push("then3"));
  (async () => { log.push("a0"); await null; log.push("a1"); await null; log.push("a2"); })();
  log.push("sync");
  await new Promise(r => setTimeout(r, 0));
  return log;
}
