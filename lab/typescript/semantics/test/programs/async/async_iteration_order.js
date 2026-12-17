const sleep = (ms, v) => new Promise(r => setTimeout(() => r(v), ms));
export async function main() {
  const tasks = [sleep(4, "x"), sleep(1, "y"), sleep(2, "z")];
  const order = [];
  for (const t of tasks) t.then(v => order.push(v));
  const results = [];
  for (const t of tasks) results.push(await t);
  return [results, order];
}
