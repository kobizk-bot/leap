export function main() { return Promise.resolve(3).then(null, 5).then(undefined).then(x => [x]); }
