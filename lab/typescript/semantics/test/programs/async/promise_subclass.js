class MyP extends Promise {}
export async function main() { const p = MyP.resolve(1); const q = p.then(x => x); return [p instanceof MyP, q instanceof MyP, await q]; }
