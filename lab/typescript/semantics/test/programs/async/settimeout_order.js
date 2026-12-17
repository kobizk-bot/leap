const log = [];
export async function main() {
  setTimeout(() => log.push("t10"), 10);
  setTimeout(() => log.push("t0"), 0);
  setTimeout(() => log.push("t1"), 1);
  setTimeout(() => log.push("t5"), 5);
  setTimeout(() => log.push("t0b"), 0);
  await new Promise(r => setTimeout(r, 20));
  return log;
}
