const log = [];
export async function main() {
  const p = Promise.reject("late");
  await null;
  p.catch(e => log.push("caught " + e));
  Promise.resolve().then(() => log.push("other"));
  await new Promise(r => setTimeout(r, 0));
  return log;
}
