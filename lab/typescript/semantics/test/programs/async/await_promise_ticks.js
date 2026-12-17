const log = [];
export async function main() {
  const p = Promise.resolve();
  (async () => { await p; log.push("await p"); })();
  p.then(() => log.push("p.then"));
  (async () => { await Promise.resolve(); log.push("await new"); })();
  await new Promise(r => setTimeout(r, 0));
  return log;
}
