export async function main() { const o = { a: await 1, b: [await 2, ...(await [3, 4])] }; return [o, `${await "t"}!`, (await 5) * (await 6)]; }
