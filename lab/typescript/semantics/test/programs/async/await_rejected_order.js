const log = [];
export async function main() {
  (async () => { try { await Promise.reject("x"); } catch (e) { log.push("caught " + e); } })();
  Promise.resolve().then(() => log.push("t1")).then(() => log.push("t2"));
  await new Promise(r => setTimeout(r, 0));
  return log;
}
