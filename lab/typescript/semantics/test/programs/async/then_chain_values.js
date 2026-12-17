export function main() { return Promise.resolve(1).then(x => x + 1).then(x => { throw x * 10; }).catch(e => e + 1); }
