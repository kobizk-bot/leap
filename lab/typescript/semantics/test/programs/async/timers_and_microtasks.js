const log = [];
export async function main() {
  setTimeout(() => { log.push("timer1"); Promise.resolve().then(() => log.push("micro in timer1")); }, 0);
  setTimeout(() => log.push("timer2"), 0);
  Promise.resolve().then(() => log.push("micro"));
  await new Promise(r => setTimeout(r, 2));
  return log;
}
